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

For a more detailed human-readable summary, see [Notes/27_12_design_summary.pdf](Notes/27_12_design_summary.pdf). 

Most of these results are as expected. However, a few surprises and questions that remain open:
- Are there any architectures for which the asymptotic scaling in $n$ depends on $k$? For every case we've checked, the $k = 2$ asymptotics extend to all moment orders. We can prove this for some broad classes, but we have failed to prove that it holds universally. 
- What is the tight k-scaling? 
    - Our lower and upper bounds mostly have the same asymptotics in $n$, but not in $k$.
    - For every type of error except strong relative, for every known case, the leading-order constants at large $n$ are also independent of $k$.
    - For weak relative error, one-dimensional brickwork has depth $\Theta(k + \log(n/\varepsilon))$ for $k \le q^{n/2}$, for every local dimension $q$. The factor $\log k$ of the general theorem is not needed there.
    - For weak relative error and random gates the $k$-scaling depends on the architecture: order $nk$ gates for uniformly random pairs of sites and order $nk \log k$ for random edges of a path, for $\log n \le k \le q^{n/8}$.
    - For strong relative error, at least one architecture is known to be $\Theta(kn)$ and another is known to be $\Theta\left(\frac{k}{\log k} n\right)$. So, surprisingly, the $k$-scaling is at least sometimes dependent on the architecture. 
- Strong additive error is much more sensitive to architecture than other notions of convergence. This shows up in several places:
    - The architecture that forms a strong additive-error 2-design with the fewest gates is not the same as the fastest architecture for all other measures.
    - For high-degree trees, there is a phase transition from log depth to superpolylogarithmic as degree increases. We do not know the exact degree at which this transition happens or whether there is another phase between.   
    - Depth does not always correspond to lightcone spreading. It seems instead to be determined by a less standard notion of operator spreading, which is usually the same as lightcone spreading but occasionally much slower. 
    
## Spectral gaps
The spectral gap of the $t$-th moment operator of a 1D brickwork circuit with n qudits of any dimension is exactly $1-\frac{2q}{q^2+1} \cos\left(\frac{\pi}{n}\right)$. The proof extends the ideas of [arXiv:2609.40164](https://arxiv.org/abs/2609.40164) to $q \ne 2$. 

The spectral gap of the $t$-th moment operator of any connected block on $n$ qudits is at least $1-\sqrt{28/29}$. This removes the depth-dependence of [arXiv:2310.19783](https://arxiv.org/abs/2310.19783). The conjecture that the 1D brickwork is extremal on this measure remains open. 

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
