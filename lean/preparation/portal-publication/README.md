# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum area ratio of the separable joint numerical range for two locally traceless two-qubit product observables

## Original statement

    Is the least possible value of
    $$
    \frac{\operatorname{area} L_{\mathrm{SEP}}(A_1,A_2)}
         {\operatorname{area} L(A_1,A_2)}
    $$
    equal to $\tfrac12$ over all pairs of independent, locally traceless product observables on two qubits? This asks for both the lower bound $\tfrac12$ for every admissible pair and a pair attaining it.

## Source or original work

    Simnacher, Czartowski, Szymański, and Życzkowski, Confident entanglement detection via separable numerical range, Physical Review A, 2021. Section Two, subsection C, pages five and six, the paragraph following Theorem Nine and Table One.

## Definitions and assumptions

    For each $i\in\{1,2\}$, write $A_i=B_i\otimes C_i$, where $B_i$ and $C_i$ are traceless Hermitian complex $2\times2$ matrices. A density matrix is a positive semidefinite complex matrix of trace one. Let $\mathcal D$ be the density matrices on $\mathbb C^2\otimes\mathbb C^2$. Let $\mathcal D_{\mathrm{sep}}$ be their separable subset, consisting of finite sums $\rho=\sum_j p_j\sigma_j\otimes\tau_j$ with $p_j\ge 0$, $\sum_j p_j=1$, and two local density matrices $\sigma_j,\tau_j$ for every $j$.
    
    For either state set $S$, define
    $$
    L_S(A_1,A_2)=\left\{ \bigl(\operatorname{Tr}(\rho A_1),\operatorname{Tr}(\rho A_2)\bigr):\rho\in S \right\}\subseteq\mathbb R^2.
    $$
    Use $L=L_{\mathcal D}$ and $L_{\mathrm{SEP}}=L_{\mathcal D_{\mathrm{sep}}}$. Area is two-dimensional Lebesgue measure. The measurements are independent when $A_1,A_2$ are linearly independent over $\mathbb R$. Equivalently here, the ordinary joint numerical range has positive area.
