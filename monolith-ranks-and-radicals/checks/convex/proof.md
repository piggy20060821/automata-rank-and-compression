# A triangular rank bound from a family of state subsets

## Finite transformations

Let a finite set Q of size n≥2 carry arbitrary total transformations called letters. They act on the right. For a family F of subsets of Q suppose

1. it contains Q and every singleton,
2. it is closed under nonempty intersections and under unions of two members that meet,
3. it is closed under the image by each letter,
4. every member of size at least two has size at least h, where 3≤h≤n.

Empty sets may be included or omitted. Suppose a word mapping Q to a singleton exists. Put T(j)=j(j+1)/2. Then at each defect k with 1≤k≤n−1, some word of length at most
\[
 T\left(\min\left\{\left\lfloor\frac{n-1}{h-1}\right\rfloor,
                    \left\lceil\frac{k}{h-1}\right\rceil\right\}\right)
\]
has rank at most n−k. In particular the first expression in the minimum bounds the number of paid stages up to reset, inside the triangular number. The constants are attained for n=1+d(h−1) at all k.

This is a condition on actual letter images of subsets, not on inverse images. The known tree-convex fibre argument in round 078 requires a common tree on which all word fibres are connected. No such tree is assumed here. The new step beyond the image tree of rounds 102 and 103 is to work at all set sizes and to allow the collapsed pieces to acquire new two-point images in a quotient. The latter are free when the already purchased suffix is restored.

## Proof

For an integer s let P_s be the partition into components formed by joining the points within every member of F of size <s. Each component, including a singleton, belongs to F. A nontrivial one is a union of a finite chain of overlapping pieces, allowing each new piece to meet the union so far. Letters take blocks into blocks, since images of every joining set again have size <s.

For |E|=s put c(E)=the number of P_s-blocks meeting E. Among s-element members of F retain the subfamily H_s with c(E)≥h. All smaller members will already have been dealt with by an actual suffix u. Specifically u is constant on each P_s-block. Then u automatically collapses every discarded s-member, because the image belongs to F and has size <h.

**Counting independent joins.** For every E in H_s and any component C assembled from the smaller members and *other* members of H_s, E cannot be contained in C. Indeed the initial singleton and individual pieces cannot contain it. If the union of two previously assembled, overlapping pieces contained E for the first time, both intersections with E would be proper members of F or empty. Each such intersection meets at most one P_s-block, so their union cannot cover E, which meets at least three. This induction works even when C is much larger than E. Thus C meets E in at most one P_s-block, by the same intersection argument. Inserting E coalesces exactly c(E) components. In any order this yields
\[
 \sum_{E\in H_s}(c(E)-1)\le |P_s|-|P_{s+1}|.\tag{1}
\]

**Moving sets with actual letters.** A letter sends E to its exact image if it stays in H_s and to a fixed sink otherwise. Once the image leaves H_s it never returns, since size and the number of P_s-blocks hit cannot increase. Thus every site can reach the sink. Starting with all d_s=|H_s| sites occupied, the first loss costs at most one. After j sites have been lost, a shortest path to the sink starting at any occupied site has distinct internal sites, all unoccupied. Its length is at most j+1. It sends at least one occupied site to the sink and cannot increase the count elsewhere. Hence in at most T(j) letters one can lose at least j distinct sites, for every 0≤j≤d_s. This charges only the physical alphabet.

**Intermediate ranks.** Let v be such a word and B⊆H_s the remaining occupied sites, with |B|≤d_s−j. Under vu each member of F of size at most s maps to one point or to Eu for some E in B. On Q join the points in each Eu, E in B. The image of each P_{s+1}-block lies within one resulting component. There are at most |P_{s+1}| hit components. The total excess of their sizes over one per component is at most the sum of |Eu|−1 over B, since adding any nonempty set of t points joins at most t components. Since |Eu|≤c(E), (1) gives
\[
 |Qvu|\le |P_{s+1}|+\sum_{E\in B}(c(E)-1)
 \le |P_s|-j(h-1).
\]
When j=d_s, the word vu actually collapses every P_{s+1}-block, so it is a permissible suffix at the next size.

Start with the empty suffix. Work at increasing sizes, always prepending the paid words. When all sizes through n have been processed, Q itself has collapsed. This costs at most the sum of T(d_s), bounded by T of the sum of d_s; (1) implies that the latter sum is ≤floor((n−1)/(h−1)). For a defect k stop at the first s where |P_{s+1}|≤n−k. Put l=ceil((k−(n−|P_s|))/(h−1)). If d_s<l finish this whole level, otherwise pay only T(l). The previous stages cost at most T of the sum of the previous d_t, with (h−1) times that sum at most n−|P_s|. Hence the second bound follows as well.

**Sharpness.** Take a central state and d disjoint groups of h−1 further states each. Use simultaneous adjacent transpositions of the groups and a letter collapsing group one onto the central state. The family consists of all singletons and all unions of groups together with the central state. The sum of indices of occupied groups decreases by at most one per letter. Losing j groups costs exactly T(j) by successively bringing groups 1 through j to the first position and collapsing them.

## Sources and boundary

The contact with round 067 is the use of a paid suffix for a genuine quotient. Round 078 considered a basis for kernels rather than this family of images. The example of sharpness is reused from 102. For h=2 the first union of two pieces can cover E. The classical Černý automaton shows that replacing h≥3 by h=2 would make the formula false as soon as n≥3. All the hypotheses except absence of pairs hold for the full powerset of any automaton. The hypothesis is stronger than having no rank-two word. The eight-state witness from 103 has ranks 1,3,8, yet its translates of the rank-three image force pairs by overlaps. The result is conditional and does not settle the general Černý conjecture or the general minimum-rank bound. The intermediate ranks here concern synchronizing automata satisfying the displayed hypotheses.
