# Perfect edge transfer in a bipartite graph of minimum degree four

**Theorem.** There exists a connected simple bipartite graph with 64 vertices, 240 edges and minimum degree four in which the standard edge state of one edge evolves exactly into the standard edge state of another after 30 steps. This gives an affirmative answer to the minimum-degree question in Section 10 of Chen, Godsil, Sobchuk and Zhan's *Hamiltonians of Bipartite Walks*. [Published paper](https://doi.org/10.37236/12040) · [Preprint, p. 26](https://arxiv.org/pdf/2207.01673v1#page=26)

## The graph

Replace the vertices of a 16-cycle, in cyclic order, by independent sets of sizes

$$
(1,1,5,3,5,3,5,9,\ 1,1,5,3,5,3,5,9).
$$

Join every vertex of each layer to every vertex of the next layer, including the last and first. Color the layers by parity. A vertex in layer $i$ has degree $s_{i-1}+s_{i+1}$, where $s_i$ is the layer size and indices are taken modulo 16. The degrees are 4, 6, 10 and 12. Write $e$ for the only edge between layers 0 and 1, and $f$ for the only edge between layers 8 and 9.

## The walk and proof

For each vertex in one color class, reflect the amplitudes on its incident edges by replacing each value with twice their mean minus that value. A step $U$ reflects first at the odd layers and then at the even layers. The claim is the vector equality $U^{30}\delta_e=\delta_f$ over the complex numbers.

The amplitudes that are constant on the edges between each consecutive pair of layers form an invariant subspace. Its 16 coordinates are indexed by the layer interfaces. The numbers of edges in consecutive interfaces are

$$
(w_0,\ldots,w_7)=(1,5,15,15,15,15,45,9),
$$

repeated twice. At layer $i$, the two incident interface amplitudes $a,b$ both use the mean $(w_{i-1}a+w_i b)/(w_{i-1}+w_i)$. Indeed dividing both weights by $s_i$ gives the numbers of neighbors on the two sides of each vertex in this layer.

Translation by eight layers commutes with both reflections. In each of its two eigenspaces, write the last eight amplitudes as $\varepsilon$ times the first eight, with $\varepsilon=1$ or $-1$. The two entries indexed by $j=i-1$ and $i$ modulo eight undergo the local update

$$
\frac{1}{w_j+w_i}
\begin{pmatrix}
w_j-w_i & 2w_i \\
2w_j & w_i-w_j
\end{pmatrix}.
$$

At the wraparound pair $(7,0)$ multiply the two off-diagonal entries by $\varepsilon$. Multiplying the four odd-layer blocks, then applying the four even-layer blocks, gives the two rational operators $U_+$ and $U_-$. Their characteristic polynomials are

$$
\begin{aligned}
\chi_+(z)&=(z-1)^2(z+1)^2(z^2-z+1)(z^2+z+1),\\
\chi_-(z)&=z^8-z^6+z^4-z^2+1.
\end{aligned}
$$

The operators are unitary in the inner product weighted by the interface sizes. The roots of $\chi_+$ are sixth roots of unity, so $U_+^6=I$. Since $(z^2+1)\chi_-(z)=z^{10}+1$, Cayley–Hamilton gives $U_-^{10}=-I$. At time 30 the action is therefore $+I$ on the symmetric part and $-I$ on the antisymmetric part. This is precisely translation by eight layers. Both distinguished interfaces contain a single edge, which proves the stated transfer between the individual edge states.
