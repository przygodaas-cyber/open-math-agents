"""Look for any cardinality-increasing exchange that deletes at most four old residues.

Run beside lts142_verify_cores.py. Every size-increasing modification inserts at least
one previously unused x. For its insertion to be possible, the deletion must cover
every pair of old residues that completes a progression with x. Minimal covers of
size at most four suffice to enumerate candidates. A further deletion may be needed
when a pair of inserted points forms a progression with a retained old point.
"""
from itertools import combinations
from lts142_verify_cores import ROWS, unit_core, completions, is_free


def minimal_covers(edges, limit):
    solutions = set()
    def visit(deleted):
        if any(old <= deleted for old in solutions):
            return
        uncovered = next((pair for pair in edges if deleted.isdisjoint(pair)), None)
        if uncovered is None:
            solutions.difference_update([old for old in solutions if deleted < old])
            solutions.add(deleted)
        elif len(deleted) < limit:
            for residue in uncovered:
                visit(deleted | {residue})
    visit(frozenset())
    return solutions


def examine(q, original, limit=4):
    obstructions = [[] for x in range(q)]
    for a, b in combinations(sorted(original), 2):
        for x in set(completions(a,b,q)):
            obstructions[x].append((a,b))
    covers = {}
    for x, pairs in enumerate(obstructions):
        if x not in original:
            small = minimal_covers(pairs,limit)
            if small:
                covers[x] = small
    all_covers = set().union(*covers.values())
    pending = [frozenset()]
    examined = set(pending)
    while pending:
        deleted = pending.pop()
        eligible = [x for x, small in covers.items() if any(mask <= deleted for mask in small)]
        for size in range(len(deleted)+1, min(limit+1,len(eligible))+1):
            for new_points in combinations(eligible,size):
                additions = set(new_points)
                forced_deletions = set(deleted)
                for a,b in combinations(new_points,2):
                    thirds = completions(a,b,q)
                    if not additions.isdisjoint(thirds):
                        break
                    forced_deletions.update(original.intersection(thirds))
                    if len(forced_deletions) >= size or len(forced_deletions) > limit:
                        break
                else:
                    return len(examined), (forced_deletions,new_points)
        if len(deleted) < limit:
            for cover in all_covers:
                combined = cover | deleted
                if len(combined) <= limit and combined not in examined:
                    examined.add(combined)
                    pending.append(combined)
    return len(examined), None


if __name__ == "__main__":
    for q,g,t,extras in ROWS:
        original = unit_core(q,g,t) | set(extras)
        assert is_free(original,q)
        number, result = examine(q,original)
        print(q,len(original),number,result,flush=True)
        assert result is None
