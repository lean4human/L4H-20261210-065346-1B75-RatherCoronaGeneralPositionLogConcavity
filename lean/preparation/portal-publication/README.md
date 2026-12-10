# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the corona with $K_1$ preserve log-concavity of the general position polynomial? (Rather, §7)

## Original statement

    Let $G$ be a finite simple undirected graph. If the coefficients of its general position polynomial $\psi(G;x)$ are log-concave, must the coefficients of $\psi(G\circ K_1;x)$ also be log-concave?

## Source or original work

    Bilal Ahmad Rather, Explicit Formulas and Unimodality Phenomena for General Position Polynomials, arXiv:2603.06930v3 (24 June 2026), DOI 10.48550/arXiv.2603.06930. The unnumbered question opens §7 on p. 28. The same section gives the counterexample on p. 29.

## Definitions and assumptions

    The corona $G\circ K_1$ is formed by adding one new vertex for each vertex of $G$ and joining it only to that vertex. A subset $S\subseteq V(G)$ is in general position if no vertex of $S$ lies on a shortest path between two other vertices of $S$. Equivalently, there are no pairwise distinct $u,v,w\in S$ in the same connected component with $d_G(u,w)=d_G(u,v)+d_G(v,w)$, where $d_G$ is shortest-path distance.
    
    Let $\alpha_k(G)$ count the $k$-element general position subsets of $V(G)$. The general position polynomial is
    $$
    \psi(G;x)=\sum_{k\ge 0}\alpha_k(G)x^k.
    $$
    Its coefficients are log-concave when $\alpha_k(G)^2\ge\alpha_{k-1}(G)\alpha_{k+1}(G)$ for every $1\le k<\deg\psi(G;x)$.
