"""Build the balanced margins and check all three projections independently."""
from collections import Counter, defaultdict
from fractions import Fraction


def require(ok, label):
    if not ok:
        raise ValueError(label)


def cycle(items):
    return dict(zip(items, items[1:] + items[:1]))


def build(equations):
    """Each equation is a tuple of names, including repetitions."""
    require(equations and all(len(e) in (2, 3) for e in equations), "arity")
    groups, by_name, name = [], defaultdict(list), {}
    for equation in equations:
        group = []
        for x in equation:
            h = len(name)
            name[h] = x
            group.append(h)
            by_name[x].append(h)
        groups.append(group)
    sigma = {i: j for occurrences in by_name.values() for i, j in cycle(occurrences).items()}
    tau = {i: j for group in groups for i, j in cycle(group).items()}
    columns = []
    for h in name:
        for s in range(3):
            p, n, v = ("P", h, s), ("N", h, s), ("V", h, s)
            turn = ("N", sigma[h], 0) if s == 2 else ("N", h, s+1)
            for a, b, t, q in [(p, v, s, h), (v, ("N", tau[h], s), s+1, tau[h]),
                                (p, n, s+2, h), (p, turn, s+1, h)]:
                columns.append(((a, b), (t % 3, (t+1) % 3), q))
    for group in groups:
        for s in range(3):
            outputs = (s, (s+2) % 3) if len(group) == 2 else (s, (s+1) % 3, (s+2) % 3)
            columns.append((tuple(("V", h, s) for h in group), outputs, None))
    return name, tau, columns


def inspect(graph):
    name, tau, columns = graph
    h = len(name)
    rows, sinks = Counter(), Counter()
    for incident, colors, _ in columns:
        require(len(incident) == len(set(incident)) == len(colors) == len(set(colors))
                and len(colors) in (2, 3), "column degree")
        rows.update(incident)
        sinks.update(colors)
    require(rows == Counter({(a, i, s): 3 for a in "PNV" for i in name for s in range(3)}),
            "row degrees")
    require(sinks == Counter({s: 9*h for s in range(3)}), "terminal totals")
    j = sum(q is None for _, _, q in columns) // 3
    require(len(columns) == 12*h + 3*j, "column count")
    n = len(rows) + len(columns) + 6
    edges = 3*len(rows) + sum(rows.values()) + sum(sinks.values())
    require(n <= 66*j+6 and edges == 81*h, "size")
    return n, edges


def lift(graph, values, m):
    name, tau, columns = graph
    table = {}
    for w, (incident, colors, q) in enumerate(columns):
        if q is not None:
            x = values[name[q]]
            for row, t in zip(incident, (x, m-x)):
                for i, count in zip(colors, (t, m-t)):
                    table[row, i, w] = count
        else:
            for row in incident:
                _, h, s = row
                x, y = values[name[h]], values[name[tau[h]]]
                for k, count in enumerate((x, m-x-y, y)):
                    if count:
                        table[row, (s+k) % 3, w] = count
    return table


def targets(graph):
    """One equation on each present edge. Missing entries are forced to zero."""
    name, _, columns = graph
    cells = {}
    for w, (incident, colors, _) in enumerate(columns):
        for row in incident:
            for i in colors:
                cells[row, i, w] = (("R", row, i), ("M", row, w), ("C", w, i))
    return cells


def check(graph, table, m):
    inspect(graph)
    cells = targets(graph)
    margins = dict.fromkeys((t for triple in cells.values() for t in triple), 0)
    for cell, count in table.items():
        require(cell in cells, "ineligible cell")
        require(type(count) is int and 0 <= count <= m, "integer entry")
        for t in cells[cell]:
            margins[t] += count
    for (kind, _, _), total in margins.items():
        require(total == m, kind + " projection")


def unique_solution(graph):
    """Exact elimination on the actual table, independent of the link parameters.
    Intended only for the examples with a unique rational solution at scale 1.
    """
    cells = targets(graph)
    rows = defaultdict(dict)
    for j, triple in enumerate(cells.values()):
        for t in triple:
            rows[t][j] = Fraction(1)
    pivots = {}
    for row in rows.values():
        rhs = Fraction(1)
        while row:
            j = min(row)
            scale = row.pop(j)
            if j not in pivots:
                pivots[j] = {k: v/scale for k, v in row.items()}, rhs/scale
                break
            other, val = pivots[j]
            rhs -= val*scale
            for k, v in other.items():
                row[k] = row.get(k, 0) - scale*v
                if not row[k]:
                    del row[k]
        else:
            require(rhs == 0, "inconsistent system")
    require(len(pivots) == len(cells), "free variable")
    x = {}
    for j in reversed(range(len(cells))):
        row, rhs = pivots[j]
        x[j] = rhs - sum(x[k]*v for k, v in row.items())
        require(x[j] >= 0, "negative solution")
    return {cell: x[j] for j, cell in enumerate(cells)}

