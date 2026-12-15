# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is there a non-unital qubit channel with zero quantumness power?

## Original statement

    Does there exist a qubit channel $\Lambda$ with $\Lambda(I_2)\ne I_2$ and quantumness power $C(\Lambda)=0$? Equivalently, does there exist such a non-unital channel with $Q(\Lambda(\mathcal E))\le Q(\mathcal E)$ for every finite input ensemble? A one-state ensemble always attains zero gain.
    
    Song and Li ask this as the first question in their concluding paragraph on further work.
    
    > Can we find any non-unital qubit channel without quantumness power?

## Source or original work

    Hongting Song and Nan Li, Quantumness and Dequantumness Power of Quantum Channels, Entropy 24(8), article 1146 (18 August 2022). DOI 10.3390/e24081146. Section 5, page 10, first numbered question in the final paragraph of the conclusion.

## Definitions and assumptions

    A finite qubit ensemble is $\mathcal E=((p_i,\rho_i))_{i=1}^m$, where $m\ge 1$, $p_i\ge 0$, $\sum_i p_i=1$, and each $\rho_i$ is a positive semidefinite matrix in $M_2(\mathbb C)$ with trace one. Write $[A,B]=AB-BA$. The quantumness of the ensemble is
    $$
    Q(\mathcal E)=-\sum_{i,j=1}^m p_i p_j\,\operatorname{tr}\bigl([\rho_i,\rho_j]^2\bigr).
    $$
    
    A qubit channel $\Lambda:M_2(\mathbb C)\to M_2(\mathbb C)$ is complex-linear and trace-preserving on all input matrices. It is completely positive, so $\Lambda\otimes\mathrm{id}_{M_n(\mathbb C)}$ preserves positive semidefiniteness for every positive integer $n$. The output ensemble $\Lambda(\mathcal E)=((p_i,\Lambda(\rho_i)))_{i=1}^m$ retains the input weights. The quantumness power is the maximum gain over all finite input ensembles,
    $$
    C(\Lambda)=\max_{\mathcal E}\bigl(Q(\Lambda(\mathcal E))-Q(\mathcal E)\bigr).
    $$
