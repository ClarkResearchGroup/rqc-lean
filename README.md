# rqc-lean
This repository contains
- Lean primitives for moments of Haar-random unitary circuits, incl. Weingarten calculus and Harish-Chandra's formula (`RqcLean` library)
- Formalizations of various new results

A few of the results were initially found by humans, but most came from Claude making substantial progress beyond the research notes I gave it. Some of it may get written up eventually; you can contact me if you'd like something citable for a particular result. None of the Lean code is human-verified.

[MAP.md](MAP.md) describes the code layout.

# Noteworthy results

## Approximate unitary designs
We resolve a wide range of open questions about approximate unitary designs in circuits of Haar-random local gates. The results cover a wide class of architectures, several notions of approximate design, and all moment orders. Some key observations:
- Weak designs are controlled by connectedness, and anticoncentration and weak relative-error $2$-design time are similar.
- Strong additive-error designs are controlled by a particular notion of operator spreading
- $k$-design time is close to 2-design time under some mild conditions on the architecture
- Exact leading constants for several standard architectures
- Explicit constructions of the fastest and slowest-scrambling possible architectures in various classes

For a detailed human-readable summary, including tables of key bounds and a list of open questions, see [docs/27_12_design_summary.pdf](docs/27_12_design_summary.pdf). 

## Spectral gaps
The spectral gap of the $t$-th moment operator of a 1D brickwork circuit with n qudits of any dimension is exactly $1-\frac{2q}{q^2+1} \cos\left(\frac{\pi}{n}\right)$. The proof extends the ideas of [arXiv:2609.40164](https://arxiv.org/abs/2609.40164) to $q \ne 2$. 

The spectral gap of the $t$-th moment operator of any connected block on $n$ qudits is at least $1-\sqrt{2q/(q^2+1)}$ (for qubits $1-\sqrt{4/5}>0.105$). This removes the depth-dependence of [arXiv:2310.19783](https://arxiv.org/abs/2310.19783). The conjecture that the 1D brickwork is extremal on this measure is proved for $t = 2$ on every graph (`brickworkExtremalTwoCopies`). For $t > 2$ it is proved for gates on an open chain in any order, if $q \ge 3$ or $t \le 3$ (`brickworkExtremalChain`), and not formalized for other graphs. 

For random gates, where each gate acts on a random pair of qudits, the spectral gap of the $t$-th moment operator is the smallest probability $c$ that a gate crosses a cut, up to a constant: it lies between $\frac{(q-1)^2}{2(q^2+1)} c$ and $c$ for every $t \ge 2$ and every graph (`randomGateGap`, `randomGateGapUpper`; for qubits between $c/10$ and $c$). 

For every random circuit of two-qudit Haar gates, two copies control $t$ copies. Let $\|M-E\|_t$ be the norm of the $t$-th moment operator $M$ minus its Haar value $E$. Then $\|M-E\|_t\le\|M-E\|_2^{1/2}$ if $q\ge3$ or $t\le3$, and $\|M-E\|_t\le\|M-E\|_2^{0.42}$ for qubits and every $t$ (`gapOfTwoCopies`, `gapOfTwoCopiesQubit`). If all gates act on neighbouring sites of an open chain, then $\|M-E\|_t=\|M-E\|_2$ for every $t\ge2$, if $q\ge3$ or $t\le3$ (`chainGapEqTwoCopies`). For qubits this was known for brickwork and for one random gate per step ([arXiv:2609.40164](https://arxiv.org/abs/2609.40164)).

Consequently strong $k$-designs can be built from strong 2-designs. Take independent random circuits of two-qudit Haar gates, each of which is a strong 2-design with relative error $1/2$, and run them one after the other. Then $4.8\left(1+\frac{\log_q n}{n}\right)\left(k+\frac{\log_q(1/\varepsilon)}{2n}\right)$ of them form a strong $k$-design with relative error $\varepsilon$, whatever the circuits are (`strongRelOfStrongTwoDesigns`). For constant $\varepsilon$ and large $n$ this is about $4.8k$. The gates must be Haar random: random Clifford gates have the same second moments and never form a $k$-design for large $k$.

## Moment operator structure
The t-th moment operator of any random circuit is block-triangular with respect to a filtration by "Brauer levels". This is just a slightly nicer version of ideas used in [arXiv:2411.13739](https://arxiv.org/abs/2411.13739) and [arXiv:2511.12700](https://arxiv.org/abs/2511.12700). 

## Weakly monitored circuits
Consider a d-dimensional system undergoing alternate rounds of random unitary evolution and weak measurement. How fast does an initial mixed state purify? We give an explicit equation for the von Neumann entropy in a suitable limit. Other spectral properties of the resulting state also concentrate. These results are closely related to [arXiv:2312.09216](https://arxiv.org/abs/2312.09216) (Bulchandani, Sondhi, Chalker), [arXiv:2312.17744](https://arxiv.org/abs/2312.17744) (De Luca, Liu, Nahum, Zhou) and [arXiv:2512.02934](https://arxiv.org/abs/2512.02934) (Wang, Altman, Garratt). 

We also give a nice description of the evolution of spectral properties in a version of this model with noise. 

# Acknowledgments
The most defensible contributors list for this project contains either all humans or none. Nevertheless it seems useful to mention a few concrete contributions. 
- LLMs:
    - Claude models, primarily Opus 5.5/5.6, wrote all Lean code and developed most of the proof ideas (85 main instances and ~3,000 subagents)
    - Astra 6.2/6.3 was responsible for the key steps in the $k > 2$ results
- Humans who contributed non-public text, either prompts or research notes:
    - Daniel Belkin (~1400 prompts, in total ~24,000 words)
    - James Allen
    - Antonio Mele
    - Niklas Ziereis 
    - Salvatore F.E. Oliviero
- Those who contributed to discussions about the shape and goals of the repository:
    - Júlia Barberà
    - Teo Parella
    - Jens Eisert
    - Bryan Clark
- Those whose conversations with me substantially influenced these results:
    - Marcus Heinrich
    - Jonas Haferkamp
    - Nicholas LaRacuente
    - Felix Leditzky
    - Tianci Zhou
- Public papers which were used very directly as ingredients in the Lean proofs:
    - Zhi Li, [arXiv:2612.28380](https://arxiv.org/abs/2612.28380) (weak and strong relative-error $k$-designs)
    - Ziyuan Dong and Xiang Fan, [arXiv:2609.40164](https://arxiv.org/abs/2609.40164) (spectral gap of 1D circuits)
    - Thomas Schuster, Jonas Haferkamp and Hsin-Yuan Huang, [arXiv:2407.07754](https://arxiv.org/abs/2407.07754) (gluing lemma)
    - [Two weak make one strong, against quantum queries](https://github.com/anthropics/crypto-notes), note 000117, by Claude (strong $k$-designs from two weaker halves)
    - Li Gao, Marius Junge, Nicholas LaRacuente and Haojian Li, [arXiv:2209.11684](https://arxiv.org/abs/2209.11684) (quasi-factorization of relative entropy)
    - Dániel Virosztek, [arXiv:1910.10447](https://arxiv.org/abs/1910.10447), and Suvrit Sra, [arXiv:1110.1773](https://arxiv.org/abs/1110.1773) (triangle inequality for the quantum Jensen-Shannon divergence)
    - James Allen, Daniel Belkin and Bryan K. Clark, [arXiv:2411.13739](https://arxiv.org/abs/2411.13739) (structure of the moment operator)
