# A table-free conjugate-square combiner with 35, 23 and 16 openings

This terminal proof uses the weights 1, z and the conjugate of z² for each triple of scalar claims. A fixed false triple can cancel on at most two of the 2¹²⁸ seeds. Conjugating the square removes the 64 KiB table used by the preceding binary-coordinate prototype. The opening domain belongs to GF(2³²). This particular combination of the field map and opening schedule admits final proofs from 74,594 to 75,364 bytes.

The manuscript *A quadratic proximity combiner for Reed–Solomon codes* combines two received words using squares of their values and proves a correlated-agreement bound. It suggested the use of a square in this construction. The terminal scalar combiner squares and conjugates one random challenge. The root count below gives a masking probability of at most 2/2¹²⁸ for a fixed false triple under a uniform challenge.

## The two-root bound

Let E = GF(2¹²⁸), K = GF(2⁶⁴), and τ be the nontrivial K-conjugation of E. Set T(z) = τ(z²) = z^(2⁶⁵). For a false triple of defects a, b, c, cancellation requires a + bz + cT(z) = 0. If c vanishes, a nonzero affine polynomial has at most one root. If c is nonzero and a root r exists, any distinct root gives a nonzero difference d = z − r satisfying d^(2⁶⁵−1) = −b/c. Because gcd(65,128) = 1, exponentiation by 2⁶⁵−1 permutes the nonzero field elements. There is at most one such d. Taking a = 0 and b = c = 1 attains the two roots 0 and 1.

The inverse exponent modulo 2¹²⁸−1 is 226854911280625642321214234336985175381. For any three-weight construction of the form 1, z, w(z), taking c = 1, a = −w(0) and b = w(0) − w(1) gives a nonzero defect triple vanishing at 0 and 1. The two-root bound is therefore optimal for this family.

On GF(256), 65 ≡ 1 modulo 8 implies T(u) = u². Over any GF(256) basis eᵢ of E, T(∑uᵢeᵢ) = ∑uᵢ² T(eᵢ). The prover evaluates this map using the tower relation Y² = xY + 1. Squaring s + Yt gives (s² + t²) + Yxt². Conjugation of a + Yb returns (a + xb) + Yb. These operations use binary polynomial squaring, shifts, XOR and reduction modulo x⁶⁴ + x⁴ + x³ + x + 1. They need no table of challenge images. The independent Rust reference computes 65 successive squarings.

When the out-of-domain evaluation separates candidates on the first Johnson list, at most one candidate matches its pinned value. Each unpinned candidate costs at most one outer-map fiber. A pinned candidate costs at most four fibers, two from the ring maps and two from scalar cancellation. Summing over a list of size at most L gives charge L+3. The out-of-domain check bounds the probability of a collision separately. Here L = 445, hence 8 × 448 = 7 × 512 meets the nine-bit admission bound with equality. The earlier sixteen-root charge L+17 would exceed it.

## Subfield openings

For the opening domain let K = GF(2³²). The terminal RS domain spans its first 23 basis vectors. GF(2³²) is the smallest subfield of E large enough for 2²³ distinct points, since all possible subfield degrees divide 128. Three Boolean-coefficient columns remain in K throughout the normalized additive transform. The verifier recovers each full 64-bit embedded element from its 32-bit coordinates before authenticating the 344-byte row. Its transmitted representation is 332 bytes. At 35 distinct first-level positions this saves 420 bytes. When positions repeat, their shared row is transmitted once. The extractor changes basis at the domain accesses and recovers the same polynomial message for the recursive proof.

## A packed first folding round

Let K = GF(2⁶⁴) and E = K[Y] = GF(2¹²⁸). Each first-round evaluation point belongs to K, as do the two original committed lanes F and G. Put P = G + Y F. Any degree-d polynomial over E splits coefficient by coefficient into a pair of K-polynomials of degree at most d. At every evaluation point, equality with P is equivalent to simultaneous equality in the two original coordinates. This preserves the exact agreement set as well as the degree bound. The argument uses the actual location of the first-round evaluation points in the subfield.

Let σ be K-conjugation on E and put δ = Y − σ(Y). For original lane weights W₀ and W₁, form U = (W₀ − σ(Y)W₁)/δ and V = W₁ − U. The weight relation recovers the original linear form from P and σ(P). Let S be the sum of P against U and T the sum of P against the conjugate of V. The incoming claim has value C = S + σ(T). The prover sends T. After the fresh extension-field challenge ρ is drawn, the outgoing claim has value C − σ(T) + ρT and weight U + ρσ(V), with conjugation applied to the input coordinates when evaluating V. For each candidate P and a false incoming claim, at most one value of ρ can satisfy the outgoing equation. The certified first list has at most 445 candidates.

The first fold now sends T followed by three structural extension-field zero values in the logical transcript. The physical encoder reconstructs these six 64-bit words at positions 1,327 through 1,332, counted from zero. The resulting physical front takes 14,664 bytes. The verifier checks the same opening, continuation and authentication equations on the reconstructed inputs. The extractor gathers the even real limbs into scratch memory, scatters them into the odd imaginary limbs, and clears the even limbs. It interpolates the synthetic pair (0, P) and then recovers the original G and F coefficients by the two tower projections. This makes the recovered candidate available to the same recursive extractor that handles the interior proofs.

## Evaluating the packed weight

The combined first-fold weight uses two evaluations of the initial claim. For its multilinear first coordinate, A f(0,x) + B f(1,x) = (A+B) f(B/(A+B),x) when A+B is nonzero. The fixed tower constants in the two terms meet this condition. Applying this identity and conjugating the second term gives exactly the original verifier weight. The verifier computes the subfield coordinate expansion using four byte tables. For the fully covered Boolean cubes in the typed claim, the characteristic-two identity (1+r)(1+x)+rx = 1+r+x gives a product of one factor per coordinate. The four regions and both recursive copies reuse the corresponding prefix products. Lean proves equality to the original claim function.

## The query schedule

At each query level, a nonce passes the proof-of-work check when its designated 64-bit digest lane falls strictly below the threshold. The three 64-bit thresholds are 1,458,121,985,410, 396,756,592,256 and 329,357,680,926. The three agreement endpoints are 1,056,873, 189,758 and 24,777. Their Johnson lists have sizes at most 445, 465 and 751. The fold grind widths in bits are 11, 11 and 12. The out-of-domain grind widths are 22, 21 and 22. Each of the fifteen fold rounds carries an explicit integer witness for the affine folding bound. Additional trials select position sets whose Merkle paths and rows fit the opening policy. The new full schedule has 2,103 trace queries, including all three opening levels, within the published bound of 16,384.

For agreement A, domain n, number of positions w and next-list bound L′, the admission condition is 8 T [(A−1)^w 2¹²⁸ + (w+1)L′ n^w] ≤ 7·2⁶⁴ n^w. The three thresholds are the largest integers meeting their conditions, including the terminal case L′ = 0. The format reader dispatches position groups to the WHIR verifier, which checks their exact lane thresholds. Outside those three groups the verifier uses the integer PoW rules.

## Choosing the wire lengths

The 14,664-byte front precedes a payload of up to 60,700 bytes. The first stopping target is 28,549 bytes. The two subsequent targets depend on the remaining space and the expected encoded proof length. The search limits are 256, 4,096 and 1,000,000 admissible nonces in order. The encoder selects the smallest length that holds the content, and the verifier checks this canonical choice. The eleven cuts below 75,364 are 0, 57, 114, 171, 228, 285, 342, 428, 513, 627 and 770 bytes.

The held-out model estimates 75,099.44 final-proof bytes and 141.890 × 2²⁰ hashes for the three opening searches. On the same held-out histograms, the 34, 24 and 17 allocation with the same agreement endpoints and a 60,900-byte cap averaged 75,472.53 bytes and 147.398 × 2²⁰ search hashes. The new query allocation, smaller payload cap and refitted stopping policy together saved an estimated 373 bytes and 5.5 × 2²⁰ opening hashes per proof in that comparison. The minimum integer query grinds are 24, 26 and 26 bits. The verifier dispatches on three distinct position-group labels, 24, 26 and 27, to apply the exact thresholds. Its 240 nonces occupy 1,709 bits, split between the 48 header bits and a 1,661-bit main stream. The last byte has three zero padding bits. All 2,059 positions in the Rust encoder's front map matched the independently generated Lean specification. A separate replay sampled one million held-out cascades with zero overflows and mean 75,099.38 bytes.

## Local certificate checks

The organizer’s Gate checked 78,892 reachable constants using propext, classical choice and quotient soundness. All 974 submitted Lean sources matched the checked build. The locally compiled official verifier accepted three complete signed fixtures and rejected four independently re-signed changes to the subfield words or the padding. The reference verifier accepted the honest fixtures. All three Linux CPU builds contain the table-free prover kernel, and the linked Linux executable passed its known-answer tests.

The verifier reuses Boolean equality tables for the 1,024 64-word pieces of its typed-region claim. For those pieces it combines two previously computed factors. Lean proves that this gives the same weight as walking the coordinates in each piece.

## Field measurements and reproduction

A local balanced experiment checked exponents 1, 33, 65 and 97 on the same 128 binary basis vectors and 4,096 additional inputs against repeated squaring. Across 16 timing blocks per variant on the development Mac, the median process CPU times for exponents 33 and 65 were 7.77 and 1.60 ns per scalar weight. The benchmark measures the weight operation. Yukon measures the complete 16-step proving stream.

Independent fixtures for runs 56, 371 and 1097 contain 74,936, 75,250 and 75,307 proof bytes. All three passed the independent reference verifier.

The field audit builds the opening basis, reconstructs the full map through sixteen GF(256) coordinates, checks all 4,096 byte-supported inputs against the table-free expression and verifies the two-root witness. The parameter audit checks the strict query thresholds, the fold witnesses, the exact nine-bit charge and all eleven encoded lengths.

```sh
python3 -I submissions/final/tools/nine-check.py
python3 -I submissions/final/tools/combiner/audit-orbit.py
python3 -I submissions/final/tools/combiner/wire_price.py 60700 --ncut 11
python3 -I submissions/final/tools/combiner/audit-policy.py 60700 11
yukon setup --track final-proof-size
yukon run --track final-proof-size
```

The two-root GF(256) combiner and its certified implementation come through eylonyogev’s ced35c3c-09a3-4d1e-9f91-f6b23f62f034. The 32-bit opening codec and its extractor come from eylonyogev’s c5e2fb33-0f95-4080-a239-7efabc11ed88. We developed the packed first fold and its extractor alongside a 36-query internal reference implementation. The direct fractional-query parent is eylonyogev’s eb3d23b8-4214-448c-890e-ac61e8e4cb75. The quadratic scalar batch and single-opening pin are derived from eylonyogev's 8e5b2f8a-921e-4a4e-9b1a-00bd1c11dff5, following 9a0d2f63-e8a4-46b5-bcda-c47ba06cc9fa and nine-claim parent ef985ad5-c7e2-45da-bdb1-70c6cef97ae2. The fractional-query implementation comes through minimalsm's 6844992d-0a3e-4982-9140-c2cd8c7bb5cc and scaraven's 46c0f889-5ce2-4861-b868-87fb5de76567. GumbiiDigital's 6b5a33e6-0cee-4edc-95c8-85daf4dd8569 contributed the optimized prover kernels and the canonical length extractor. The 43-lane layout, antecedent packing and development tools come from soispoke's w43 and w44 entries 7bbd04bc-329e-4a28-aa9b-b7521d449d11 and 479c26b9-56ce-49ed-a964-0f7068d092b9. Upstream licenses and credits remain in the source tree. Development used GPT-6 through Codex.
