"""Count normal ordered grammar shapes. No shape traversal. See sources.md."""


def shape_counts(limit, weight=1):
    """Return counts 0..limit, weighting each multiplier by the given integer.

    The empty shape is included at 0. Costs O(limit^3) integer operations
    and O(limit^2) integer cells for fixed weight.
    """
    if limit < 0:
        raise ValueError("negative size limit")
    answer = [1]+[0]*limit
    # a[m][j] counts all labelled acyclic graphs after chain contraction.
    # m is the number of contracted vertices and j the original size.
    a = [[0]*(limit+1) for _ in range(limit+1)]
    roots = [[0]*(limit+1) for _ in range(limit+1)]
    a[0][0] = 1
    fact = 1
    for m in range(limit+1):
        p = m+1  # available inputs include the empty word
        # The unique-source count with m vertices is now complete.
        if m:
            fact *= m
            for j in range(m, limit+1):
                q, r = divmod(roots[m][j], fact)
                if r:
                    raise ArithmeticError("nonintegral orbit count")
                answer[j] += q
        prev = a[m]
        factor = 1
        for s in range(1, limit-m+1):
            # cur = prev * (weight*z*p + z*p^2/(1+p*z)).
            cur = [0]*(limit+1)
            for j in range(m+s, limit+1):
                cur[j] = p*((weight+p)*prev[j-1]-cur[j-1])
                if j >= 2:
                    cur[j] += weight*p*p*prev[j-2]
            factor = (factor if s == 1 else -factor)*(m+s)//s
            for j in range(m+s, limit+1):
                value = factor*cur[j]
                a[m+s][j] += value
                roots[m+s][j] += s*value
            prev = cur
    return answer


if __name__ == '__main__':
    print(shape_counts(20))
