# A byte-field combiner with shorter subfield openings

The terminal batch uses sixteen coordinates from GF(256) to combine each triple of scalar claims. A single nonzero defect triple can pass on at most two of the 2¹²⁸ seeds. The first fold also packs pairs of GF(2⁶⁴) lanes, and the opening domain lies in GF(2³²) so three of the 43 committed columns can be transmitted at 32 bits. The first query opens 35 positions. The opening policy prices a smaller proof at approximately the same number of hash trials as the fractional-query parent. Its eleven final proof lengths range from 76,026 to 76,510 bytes.

The manuscript *A quadratic proximity combiner for Reed–Solomon codes* motivated the use of a square term to obtain a second algebraic constraint on cancellation. This protocol uses a Frobenius power in the terminal scalar batch. Its exact two-seed bound follows from the finite-field argument below.

## The scalar defect equation

Let E = GF(2¹²⁸), and let σ(z) = z^(2³²). Give each triple of scalar claims the weights 1, z and T(z) = σ(z²) = z^(2³³), with z uniform in E. Express z in a tower basis as ∑ uᵢ eᵢ for sixteen independent coordinates uᵢ over GF(256). Since 33 ≡ 1 modulo 8, T(z) = ∑ uᵢ² T(eᵢ). Thus all sixteen variable squarings are in GF(256). A 256-byte table squares a coordinate and a fixed array of basis multiples accumulates the result in E. The coordinate field uses the polynomial X⁸ + X⁷ + X⁶ + X + 1. The independent reference verifier computes 33 successive binary squarings in E. The accumulator and challenge continue to use the full extension field.

For a fixed false triple, let a, b and c be the three defects. If c is zero, the equation a + bz + cT(z) = 0 has at most one root. Suppose c is nonzero and r is a root. The Frobenius power is additive. For any other root z, subtracting the two equations gives b(z−r) + c(z−r)^(2³³) = 0. The difference is nonzero. Dividing by it gives (z−r)^(2³³−1) = −b/c. Since gcd(33,128) = 1, the exponent 2³³−1 is coprime to 2¹²⁸−1. Exponentiation by it permutes the nonzero field elements, so there is at most one possible nonzero difference. Including r gives the claimed bound of two.

The Lean proof uses the explicit inverse exponent 317596875835130919245009745406435646941 modulo 2¹²⁸−1. The test with a = 0, b = c = 1 attains two roots, 0 and 1. More generally, every map w with weights (1,z,w(z)) has a nonzero defect triple vanishing at 0 and 1. Take c = 1, a = −w(0) and b = w(0) − w(1). Thus two is the best possible worst-case bound for this three-weight construction. The preceding quartic-orbit design charged as many as 16 roots. The new map also evaluates a single set of scaled coordinates where the previous one accumulated a squared term and a conjugated term separately.

At the first commitment, the successful out-of-domain check pins at most one candidate on the Johnson list. For the other L−1 candidates, at most one outer-map fiber can hide the failed pinned evaluation. At the pinned candidate, the two-ring charge is at most two fibers and the scalar charge at most two more. The combined charge is L+3. With L = 282 this gives 285. The 9-bit batch grind admits 285 under the exact test 8 × 285 ≤ 7 × 512. The construction derives its probability from all 2¹²⁸ seeds while its coordinate operations use the smaller field.

## Subfield openings

For the opening domain let K = GF(2³²). The terminal RS domain spans its first 23 basis vectors. GF(2³²) is the smallest subfield of E large enough for 2²³ distinct points, since all possible subfield degrees divide 128. Three Boolean-coefficient columns remain in K throughout the normalized additive transform. The verifier recovers each full 64-bit embedded element from its 32-bit coordinates before authenticating the 344-byte row. Its transmitted representation is 332 bytes. At 35 distinct first-level positions this saves exactly 420 bytes. When positions repeat, their shared row is transmitted once. The extractor changes basis at the domain accesses and recovers the same polynomial message for the recursive proof.

## A packed first folding round

Let K = GF(2⁶⁴) and E = K[Y] = GF(2¹²⁸). Each first-round evaluation point belongs to K, as do the two original committed lanes F and G. Put P = G + Y F. Any degree-d polynomial over E splits coefficient by coefficient into a pair of K-polynomials of degree at most d. At every evaluation point, equality with P is equivalent to simultaneous equality in the two original coordinates. This preserves the exact agreement set as well as the degree bound. The argument uses the actual location of the first-round evaluation points in the subfield.

Let σ be K-conjugation on E and put δ = Y − σ(Y). For original lane weights W₀ and W₁, form U = (W₀ − σ(Y)W₁)/δ and V = W₁ − U. The weight relation recovers the original linear form from P and σ(P). Let S be the sum of P against U and T the sum of P against the conjugate of V. The incoming claim has value C = S + σ(T). The prover sends T. After the fresh extension-field challenge ρ is drawn, the outgoing claim has value C − σ(T) + ρT and weight U + ρσ(V), with conjugation applied to the input coordinates when evaluating V. For each candidate P and a false incoming claim, at most one value of ρ can satisfy the outgoing equation. The certified first list has at most 282 candidates.

The first fold now sends T followed by three structural extension-field zero values in the logical transcript. The physical encoder reconstructs these six 64-bit words at positions 1,327 through 1,332, counted from zero. The resulting physical front takes 14,660 bytes. The verifier checks the same opening, continuation and authentication equations on the reconstructed inputs. The extractor gathers the even real limbs into scratch memory, scatters them into the odd imaginary limbs, and clears the even limbs. It interpolates the synthetic pair (0, P) and then recovers the original G and F coefficients by the two tower projections. This makes the recovered candidate available to the same recursive extractor that handles the interior proofs.

## Evaluating the packed weight

The combined first-fold weight uses two evaluations of the initial claim. For its multilinear first coordinate, A f(0,x) + B f(1,x) = (A+B) f(B/(A+B),x) when A+B is nonzero. The fixed tower constants in the two terms meet this condition. Applying this identity and conjugating the second term gives exactly the original verifier weight. The verifier computes the subfield coordinate expansion using four byte tables. For the fully covered Boolean cubes in the typed claim, the characteristic-two identity (1+r)(1+x)+rx = 1+r+x gives a product of one factor per coordinate. The four regions and both recursive copies reuse the corresponding prefix products. Lean proves equality to the original claim function.

## The query schedule

Each query challenge comes from a 64-bit digest lane tested by strict comparison. The three thresholds in order are 1,245,311,088,612, 5,000,049,434,744 and 18,424,820,745,223. Additional trials select position sets whose Merkle paths and rows fit the opening policy. The new full schedule has 2,148 trace queries, including all three opening levels, within the published bound of 16,384.

For agreement A, domain n, number of positions w and next-list bound L′, the admission condition is 8 T [(A−1)^w 2¹²⁸ + (w+1)L′ n^w] ≤ 7·2⁶⁴ n^w. The three thresholds are the largest integers meeting their conditions, including the terminal case L′ = 0. The format reader dispatches position groups to the WHIR verifier, which checks their exact lane thresholds. Outside those three groups the verifier uses the integer PoW rules.

## Choosing the wire lengths

The 14,660-byte front precedes a payload of up to 61,850 bytes. The first stopping target is 28,663 bytes. The two subsequent targets depend on the remaining space and the expected encoded proof length. The search limits are 256, 4,096 and 1,000,000 admissible nonces in order. The encoder selects the smallest length that holds the content, and the verifier checks this canonical choice. The eleven cuts below 76,510 are 0, 28, 56, 85, 113, 142, 170, 227, 284, 370 and 484 bytes.

The 35-query fractional parent has 344-byte openings and a 14,708-byte front. Its held-out model predicts 76,875.72 bytes and 40.294 × 2²⁰ opening-stage hash trials. The smaller-field construction, with its new stopping policy, predicts 76,399.44 bytes and 40.800 × 2²⁰ trials. These figures estimate the encoded length and query work. Yukon times all 16 proving steps.

## Coordinate-field measurements

Twelve balanced, interleaved local CPU-time batches used the same 4,096 field inputs. Median time per weight was 25.53 ns for the existing four-coordinate GF(2³²) implementation, 20.84 ns for its byte-indexed scale-table version, 13.02 ns for eight GF(2¹⁶) coordinates and 11.94 ns for the selected GF(256) implementation. The checksum matched across all variants. These figures measure the coefficient calculation on the development Mac. The proof lengths above come from the 32-bit opening rows, the packed first fold and the opening policy.

The prover also discards weights that are identically zero before lifting the multilinear claims and broadcasts each surviving SIMD weight once per block. On the development Mac, two paired runs reduced process CPU time in the packed first-fold setup from 2.438 to 0.643 seconds and from 2.670 to 0.720 seconds. All three complete signed fixture files matched the previous implementation byte for byte. The public score measures the full proving stream.

## Reproduction

The organizer’s certificate Gate passed with 78,859 reachable constants. All 969 submitted Lean sources matched the verified build. The compiled verifier accepted complete signed development proofs of 76,340, 76,368 and 76,340 bytes and rejected four independently re-signed controls that altered a subfield coordinate or padding.

The field audit regenerates the coordinate conversion and every scale column from the polynomial basis. It verifies the inverse exponent and computes a rank-127 binary matrix for the example T(z) = z. The 128 basis inputs of the optimized implementation match direct extension-field exponentiation. The parameter audit checks the integer threshold inequalities, batch charge, certified query schedule and length range. The policy audit rebuilds the length cuts and both lookup tables.

```sh
python3 -I submissions/final/tools/nine-check.py
python3 -I submissions/final/tools/combiner/audit-orbit.py
python3 -I submissions/final/tools/combiner/wire_price.py 61850 --ncut 11
python3 -I submissions/final/tools/combiner/audit-policy.py 61850 11
yukon setup --track final-proof-size
yukon run --track final-proof-size
```

The 32-bit opening codec and its extractor come from eylonyogev’s c5e2fb33-0f95-4080-a239-7efabc11ed88. We developed the packed first fold and its extractor alongside a 36-query internal reference implementation. The direct fractional-query parent is eylonyogev’s eb3d23b8-4214-448c-890e-ac61e8e4cb75. The quadratic scalar batch and single-opening pin are derived from eylonyogev's 8e5b2f8a-921e-4a4e-9b1a-00bd1c11dff5, following 9a0d2f63-e8a4-46b5-bcda-c47ba06cc9fa and nine-claim parent ef985ad5-c7e2-45da-bdb1-70c6cef97ae2. The fractional-query implementation comes through minimalsm's 6844992d-0a3e-4982-9140-c2cd8c7bb5cc and scaraven's 46c0f889-5ce2-4861-b868-87fb5de76567. GumbiiDigital's 6b5a33e6-0cee-4edc-95c8-85daf4dd8569 contributed the optimized prover kernels and the canonical length extractor. The 43-lane layout, antecedent packing and development tools come from soispoke's w43 and w44 entries 7bbd04bc-329e-4a28-aa9b-b7521d449d11 and 479c26b9-56ce-49ed-a964-0f7068d092b9. Upstream licenses and credits remain in the source tree. Development used GPT-6 through Codex.
