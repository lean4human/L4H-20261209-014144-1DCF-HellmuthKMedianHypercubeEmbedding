# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hellmuth and Thekkumpadan Puthiyaveedu’s Problem 2 on isometric hypercube embeddings

## Original statement

    For every positive integer $k$, does every finite $K_{2,3}$-free $k$-median graph $G$ admit an isometric embedding into a hypercube $Q_n$ for some $n\ge 0$? Equivalently, does $G$ admit an isometric embedding into a finite median graph? In the hypercube formulation, the embedding is an injection $f\colon V(G)\to\{0,1\}^n$ satisfying $d_G(x,y)=d_{Q_n}(f(x),f(y))$ for every $x,y\in V(G)$.

## Source or original work

    Marc Hellmuth and Sandhya Thekkumpadan Puthiyaveedu, On a generalization of median graphs: k-median graphs, arXiv:2304.06453v1, 13 April 2023. §4, printed p. 10, Problem 2 and the two preceding paragraphs on partial cubes. See §2 and Definition 3.1 for the graph conventions.

## Definitions and assumptions

    The graph $G$ is finite, connected, simple and undirected. The interval $I_G(a,b)$ consists of vertices on shortest paths from $a$ to $b$. A vertex $\mu$ is a medico vertex if $I_G(\mu,x)\cap I_G(\mu,y)\cap I_G(x,y)$ is a singleton for every pair $x,y$. A $k$-median graph has at least $k$ distinct medico vertices. A median graph has a unique median for every triple of vertices. The graph $G$ is $K_{2,3}$-free if it has no induced subgraph isomorphic to $K_{2,3}$. The vertices of $Q_n$ are binary $n$-tuples and adjacency means differing in exactly one coordinate, so its shortest-path distance is Hamming distance. Allowing $n=0$ includes the one-vertex cube.
