"""Small exact checks and fault injections. These do not prove the theorems."""
from itertools import product
from math import lcm
from rotation import build, inspect, lift, check, unique_solution, require


def reject(label, fn):
    try:
        fn()
    except ValueError as exc:
        if str(exc) == label:
            return
        raise
    raise RuntimeError(f"fault was accepted: {label}")


class Rows:
    """Construct the rows and an explicit lift from a satisfying assignment."""
    def __init__(self, m):
        self.values, self.rows, self.m = {}, [], m

    def new(self, n):
        require(0 <= n <= self.m, "range")
        k = len(self.values)
        self.values[k] = n
        return k

    def eq(self, *names):
        require(sum(self.values[i] for i in names) == self.m, "row")
        self.rows.append(names)

    def add(self, i, j, k=None):
        if k is None:
            k = self.new(self.values[i] + self.values[j])
        co = self.new(self.m - self.values[k])
        self.eq(i, j, co)
        self.eq(co, k)
        return k

    def le(self, i, j):
        self.add(i, self.new(self.values[j]-self.values[i]), j)

    def mul(self, x, n):
        require(n > 0, "multiplier")
        y = x
        for bit in bin(n)[3:]:
            y = self.add(y, y)
            if bit == "1":
                y = self.add(y, x)
        return y


def witness(formula, inputs, bits, base, tail, m):
    """Use direct comparisons with z and omit the optional padding equation."""
    rows = Rows(m)
    z = int(0 < m < tail)
    Z = rows.new(z)
    names = [rows.new(z*bit) for bit in bits]
    for clause in formula:
        winners = [j for j, (i, b) in enumerate(clause) if bits[i] == b]
        require(winners or not z, "unsatisfied")
        a = [rows.new(int(z and j == winners[0])) for j in range(3)]
        for (i, b), sel in zip(clause, a):
            if b:
                rows.le(names[i], Z)
                rows.le(sel, names[i])
            else:
                rows.le(rows.add(sel, names[i]), Z)
        rows.add(rows.add(a[0], a[1]), a[2], Z)
    d = rows.new(0)
    rows.add(d, d, d)
    for i in reversed(inputs):
        rows.le(names[i], Z)
        d = rows.add(rows.add(d, d), names[i])
    t, s = divmod(m if not z else 0, tail)
    u = rows.mul(rows.new(t), tail)
    rem = rows.new(s)
    rows.le(rem, u)
    total = rows.add(rows.add(rows.mul(Z, base), d), rows.add(u, rem))
    zero = rows.new(0)
    rows.eq(total, zero)
    rows.eq(total, zero, zero)
    graph = build(rows.rows)
    check(graph, lift(graph, rows.values, m), m)
    n, edges = inspect(graph)
    cap = 66*(28*len(formula) + 6*len(inputs) + 4*(base.bit_length()+tail.bit_length()-2)+21)+6
    require(n <= cap, "window order")
    return rows.rows, n, edges


def window():
    # Exactly one of the two input bits must be on. Both witnesses work.
    f = [((0,1), (1,1), (2,1)), ((0,1), (1,1), (2,0)), ((0,0), (1,0), (1,0))]
    assignments = [x for x in product(range(2), repeat=3)
                   if all(any(x[i] == b for i,b in c) for c in f)]
    require(len(assignments) == 4, "witness multiplicity")
    success = {4+x[0]+2*x[1] for x in assignments}
    require(success == {5, 6}, "projected lengths")
    shape = None
    for m in [0, 5, 6, 8, 9, 15, 16, 31, 2**80+7]:
        bits = next((x for x in assignments if 4+x[0]+2*x[1] == m), (0,0,0))
        rows, n, edges = witness(f, [0,1], bits, 4, 8, m)
        if shape is None:
            shape = rows
        require(rows == shape, "graph changed")
    print("two-bit window: four assignments, lengths 5 and 6;", n, "vertices,", edges, "edges")
    reject("unsatisfied", lambda: witness(f, [0,1], (1,1,1), 4, 8, 7))
    reject("row", lambda: witness(f, [0,1], (1,0,0), 4, 8, 6))
    for b in (1, 7, 2**12+5):
        for m in (0, b, b+1, 2*b+1):
            witness([((0,1),)*3], [], [1], b, b+1, m)
        bad = [((0,1),)*3, ((0,0),)*3]
        reject("unsatisfied", lambda: witness(bad, [], [1], b, b+1, b))
        witness(bad, [], [0], b, b+1, b+1)
    print("single-exception examples at 1, 7 and 4101 passed")


def small():
    for q in (2, 3, 5, 7, 11, 17):
        rows = Rows(q)
        x = rows.new(1)
        if q <= 3:
            rows.eq(*([x]*q))
        else:
            total = rows.mul(x, q)
            a = rows.new(0)
            rows.eq(a, total)
            rows.eq(a, a, total)
        graph = build(rows.rows)
        n, edges = inspect(graph)
        u = unique_solution(graph)
        denom = lcm(*(v.denominator for v in u.values()))
        require(denom == q, "denominator")
        table = lift(graph, rows.values, q)
        check(graph, table, q)
        require(all(q*v == table.get(k, 0) for k,v in u.items()), "independent solve")
        print("unique table", n, "vertices,", edges, "edges, denominator", q)
        if q == 2:
            require((n,edges) == (51,162), "toy graph")
            k = next(key for key in table if table[key] == 1)
            reject("integer entry", lambda: check(graph, {**table, k: 0.5}, q))
            reject("ineligible cell", lambda: check(graph, {**table, (k[0],3,k[2]):1}, q))
            reject("R projection", lambda: check(graph, {**table, k:0}, q))
            # Transfer within one color preserves R but violates M.
            h = next(key for key in table if key[:2] == k[:2] and key != k)
            reject("M projection", lambda: check(graph, {**table, k:0, h:2}, q))
            # Cycle the colors of all three outgoing links at this P row.
            # Every R and M sum remains unchanged, whereas C changes.
            changed = table.copy()
            for w, (incident, colors, _) in enumerate(graph[2]):
                if incident[0] == k[0]:
                    changed[k[0], colors[0], w] += 1
                    changed[k[0], colors[1], w] -= 1
            reject("C projection", lambda: check(graph, changed, q))
            name, tau, columns = graph
            ends, colors, tag = columns[0]
            reject("column degree", lambda: inspect((name, tau, [(ends,(0,0),tag)]+columns[1:])))
            reject("terminal totals", lambda: inspect((name, tau, [(ends,(0,2),tag)]+columns[1:])))
            reject("arity", lambda: build([(x,)]))


def compressed(gens, b, size, bound):
    groups = {}
    for g in sorted(gens):
        block, r = divmod(g, b)
        groups.setdefault(block, []).append(r)
    patterns = {}
    for block, residues in groups.items():
        patterns.setdefault((block//size, tuple(residues)), []).append(block*b)
    # Independently attainable sums of exactly k base terms and k residues.
    sums = {0}
    for (_, residues), blocks in patterns.items():
        a = c = {0}
        totals = {0}
        for _ in range(bound):
            a = {n+i for i in blocks for n in a if n+i <= bound}
            c = {n+i for i in residues for n in c if n+i <= bound}
            totals.update(x+y for x in a for y in c if x+y <= bound)
            if not a or not c:
                break
        sums = {x+y for x in sums for y in totals if x+y <= bound}
    return sums


def patterns():
    count = 0
    for mask in range(256):
        gens = {i+1 for i in range(8) if (mask >> i) & 1}
        direct = {0}
        for n in range(1, 25):
            if any(n-g in direct for g in gens):
                direct.add(n)
        for b, size in ((1,2), (2,2), (2,5), (3,2), (4,3)):
            require(compressed(gens, b, size, 24) == direct, "pattern mismatch")
            count += 1
    # Incorrectly sharing residues across patterns would pair base 0 with 1.
    require(1 not in compressed({2,4}, 3, 2, 8), "pattern separation")
    print("pattern compression:", count, "exact comparisons through length 24")


if __name__ == "__main__":
    small()
    window()
    patterns()
    print("PASS exact diagnostics and 13 rejected faults")
