def find_cycle(graph):
    """Iterative DFS; returns a cycle as a list of nodes, or None."""
    WHITE, GREY, BLACK = 0, 1, 2
    color = {v: WHITE for v in graph}
    for root in graph:
        if color[root] != WHITE:
            continue
        stack = [(root, iter(graph[root]))]
        color[root] = GREY
        path = [root]
        while stack:
            v, it = stack[-1]
            w = next(it, None)
            if w is None:
                color[v] = BLACK; stack.pop(); path.pop()
            elif color.get(w, BLACK) == GREY:
                return path[path.index(w):] + [w]
            elif color.get(w) == WHITE:
                color[w] = GREY; stack.append((w, iter(graph[w]))); path.append(w)
    return None

