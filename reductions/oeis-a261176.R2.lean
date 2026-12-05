import OMAStatements.S_oeis_a261176

/-!
Evaluate an arrangement by the first and second coordinate moments of the
multiples of each divisor. In label order, a witness is checked by visiting
only those multiples. The packed grids come from the archived Delacorte
contest report, including the post-contest updates for orders 20 and 23.
At order 11 the archived grid has score 429647, while the table says 429467.
-- Credit: @perturbedmuffin
-/

namespace OMA.DelacorteMoments
open Finset

/-- Sum of coordinate-square distances in terms of the first two moments. -/
theorem ordered_square_moment {P : Type*} (s : Finset P) (x : P → ℤ) :
    (∑ p ∈ s, ∑ q ∈ s, (x p-x q)^2) =
      2*((s.card : ℤ)*(∑ p ∈ s, x p ^ 2) - (∑ p ∈ s, x p)^2) := by
  have hleft :
      (∑ p ∈ s, ∑ _q ∈ s, x p^2) = (s.card : ℤ)*(∑ p ∈ s, x p^2) := by
    simp only [sum_const, nsmul_eq_mul, mul_sum]
  have hright :
      (∑ _p ∈ s, ∑ q ∈ s, x q^2) = (s.card : ℤ)*(∑ p ∈ s, x p^2) := by
    simp only [sum_const, nsmul_eq_mul]
  have hcross :
      (∑ p ∈ s, ∑ q ∈ s, 2*x p*x q) = 2*(∑ p ∈ s, x p)^2 := by
    simp only [← mul_sum, ← sum_mul]
    ring
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, hleft, hright, hcross]
  ring

end OMA.DelacorteMoments


namespace OMA.DelacorteMoments

open Finset
open OMA.S_oeis_a261176

private theorem totient_identity (a b N : ℕ) (ha : 0 < a) (haN : a ≤ N) :
    Nat.gcd a b = ∑ d ∈ Icc 1 N, if d ∣ a ∧ d ∣ b then d.totient else 0 := by
  have hg : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b ha).ne'
  have heq : (Icc 1 N).filter (fun d => d ∣ a ∧ d ∣ b) = (Nat.gcd a b).divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hda, hdb⟩
      exact ⟨Nat.dvd_gcd hda hdb, hg⟩
    · rintro ⟨hd, _⟩
      have hda := dvd_trans hd (Nat.gcd_dvd_left a b)
      have hdb := dvd_trans hd (Nat.gcd_dvd_right a b)
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hg)
      exact ⟨⟨hdpos, (Nat.le_of_dvd ha hda).trans haN⟩, hda, hdb⟩
  rw [← sum_filter, heq, Nat.sum_totient]

/-- The objective is a sum of centered coordinate moments for the divisor classes. -/
theorem cost_moments (n : ℕ) (f : Fin n × Fin n → ℕ)
    (hr : ∀ p, 1 ≤ f p ∧ f p ≤ n^2) :
    (cost n f : ℤ) =
      ∑ d ∈ Icc 1 (n^2),
        let P := univ.filter fun p : Fin n × Fin n => d ∣ f p
        (d.totient : ℤ) * ((P.card : ℤ) *
          (∑ p ∈ P, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) -
          (∑ p ∈ P, (p.1.val : ℤ))^2 - (∑ p ∈ P, (p.2.val : ℤ))^2) := by
  classical
  let Cell := Fin n × Fin n
  let D (p q : Cell) : ℕ :=
    ((p.1.val : ℤ) - (q.1.val : ℤ)).natAbs^2 +
      ((p.2.val : ℤ) - (q.2.val : ℤ)).natAbs^2
  let E (p q : Cell) : ℤ :=
    ((p.1.val : ℤ) - (q.1.val : ℤ))^2 + ((p.2.val : ℤ) - (q.2.val : ℤ))^2
  have hDE (p q : Cell) : (D p q : ℤ) = E p q := by
    simp only [D, E, Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  let P (d : ℕ) : Finset Cell := univ.filter fun p => d ∣ f p
  let M (d : ℕ) : ℤ :=
    ((P d).card : ℤ) * (∑ p ∈ P d, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) -
      (∑ p ∈ P d, (p.1.val : ℤ))^2 - (∑ p ∈ P d, (p.2.val : ℤ))^2
  have raw : (∑ p : Cell, ∑ q : Cell, Nat.gcd (f p) (f q) * D p q) =
      ∑ d ∈ Icc 1 (n^2), d.totient * ∑ p ∈ P d, ∑ q ∈ P d, D p q := by
    calc
      _ = ∑ p : Cell, ∑ q : Cell, ∑ d ∈ Icc 1 (n^2),
          d.totient * (if d ∣ f p ∧ d ∣ f q then D p q else 0) := by
        apply sum_congr rfl
        intro p _
        apply sum_congr rfl
        intro q _
        rw [totient_identity (f p) (f q) (n^2) (hr p).1 (hr p).2, sum_mul]
        apply sum_congr rfl
        intro d _
        split_ifs <;> simp_all
      _ = ∑ p : Cell, ∑ d ∈ Icc 1 (n^2), ∑ q : Cell,
          d.totient * (if d ∣ f p ∧ d ∣ f q then D p q else 0) := by
        apply sum_congr rfl
        intro p _
        rw [sum_comm]
      _ = ∑ d ∈ Icc 1 (n^2), ∑ p : Cell, ∑ q : Cell,
          d.totient * (if d ∣ f p ∧ d ∣ f q then D p q else 0) := by rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro d _
        rw [mul_sum]
        simp only [P, sum_filter]
        apply sum_congr rfl
        intro p _
        by_cases hp : d ∣ f p
        · simp only [hp, if_true, true_and, mul_sum]
        · simp [hp]
  have eval_moment (d : ℕ) :
      (∑ p ∈ P d, ∑ q ∈ P d, E p q) = 2 * M d := by
    simp only [E, M, sum_add_distrib, ordered_square_moment]
    ring
  change (( (∑ p : Cell, ∑ q : Cell, Nat.gcd (f p) (f q) * D p q)/2 : ℕ) : ℤ) =
    ∑ d ∈ Icc 1 (n^2), (d.totient : ℤ) * M d
  rw [raw, Int.natCast_div]
  push_cast
  simp only [hDE, eval_moment]
  have heq : (∑ d ∈ Icc 1 (n^2), (d.totient : ℤ) * (2 * M d)) =
      2 * ∑ d ∈ Icc 1 (n^2), (d.totient : ℤ) * M d := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  rw [heq]
  omega

end OMA.DelacorteMoments


namespace OMA.DelacorteMoments
open OMA.S_oeis_a261176 Finset

private theorem encode_injective {n : ℕ} {f : Fin n × Fin n → ℕ} {idx : ℕ → ℕ}
    (h : ∀ p, idx (f p) = n*p.1.val + p.2.val) : Function.Injective f := by
  intro p q he
  have hidx := congrArg idx he
  rw [h p, h q] at hidx
  apply (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).injective
  apply Fin.ext
  change p.2.val + n*p.1.val = q.2.val + n*q.1.val
  simpa [add_comm] using hidx

/-- Evaluate a divisor's moments by visiting just its multiples in label order. -/
theorem cost_indexed {n : ℕ} (hn : 0 < n) (f : Fin n × Fin n → ℕ) (idx : ℕ → ℕ)
    (hr : ∀ p, 1 ≤ f p ∧ f p ≤ n^2)
    (hi : ∀ p, idx (f p) = n*p.1.val + p.2.val) :
    (cost n f : ℤ) =
      ∑ d ∈ Icc 1 (n^2),
        (d.totient : ℤ) * (((n^2/d : ℕ) : ℤ) *
          (∑ j ∈ Icc 1 (n^2/d), (((idx (d*j)/n : ℕ) : ℤ)^2 + ((idx (d*j)%n : ℕ) : ℤ)^2)) -
          (∑ j ∈ Icc 1 (n^2/d), ((idx (d*j)/n : ℕ) : ℤ))^2 -
          (∑ j ∈ Icc 1 (n^2/d), ((idx (d*j)%n : ℕ) : ℤ))^2) := by
  classical
  have hf := encode_injective hi
  have hall : univ.image f = Icc 1 (n^2) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨p, _, rfl⟩ := mem_image.mp hy
      exact mem_Icc.mpr (hr p)
    · rw [card_image_of_injective _ hf]
      simp [Nat.card_Icc, pow_two]
  rw [cost_moments n f hr]
  apply sum_congr rfl
  intro d hd
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  let P := univ.filter fun p : Fin n × Fin n => d ∣ f p
  let Q := Icc 1 (n^2/d)
  have hdm : Function.Injective (fun j : ℕ => d*j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hd0 h
  have hsets : P.image f = Q.image (fun j => d*j) := by
    ext y
    have left : y ∈ P.image f ↔ y ∈ Icc 1 (n^2) ∧ d ∣ y := by
      constructor
      · rintro hy
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
        exact ⟨mem_Icc.mpr (hr p), (mem_filter.mp hp).2⟩
      · rintro ⟨hy, hdvd⟩
        rw [← hall] at hy
        obtain ⟨p, _, hpy⟩ := mem_image.mp hy
        exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hpy ▸ hdvd⟩, hpy⟩
    rw [left]
    constructor
    · rintro ⟨hy, ⟨j, rfl⟩⟩
      obtain ⟨h1, h2⟩ := mem_Icc.mp hy
      exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨by
        by_contra! h
        interval_cases j
        simp at h1, (Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using h2)⟩, rfl⟩
    · intro hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨h1,h2⟩ := mem_Icc.mp hj
      refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hd0 h1, ?_⟩, dvd_mul_right d j⟩
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp h2
  have hcount : P.card = n^2/d := by
    rw [← card_image_of_injective _ hf, hsets, card_image_of_injective _ hdm]
    simp [Q, Nat.card_Icc]
  have hsum (G : ℕ → ℤ) :
      (∑ p ∈ P, G (f p)) = ∑ j ∈ Q, G (d*j) := by
    rw [← sum_image (fun _ _ _ _ e => hf e), hsets,
      sum_image (fun _ _ _ _ e => hdm e)]
  have hx (p : Fin n × Fin n) : idx (f p)/n = p.1.val := by
    rw [hi, add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt p.2.isLt, zero_add]
  have hy (p : Fin n × Fin n) : idx (f p)%n = p.2.val := by
    rw [hi, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  have hA : (∑ p ∈ P, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) =
      ∑ j ∈ Q, (((idx (d*j)/n : ℕ) : ℤ)^2 + ((idx (d*j)%n : ℕ) : ℤ)^2) := by
    simpa only [hx, hy] using hsum (fun i => ((idx i/n : ℕ) : ℤ)^2 + ((idx i%n : ℕ) : ℤ)^2)
  have hX : (∑ p ∈ P, (p.1.val : ℤ)) = ∑ j ∈ Q, ((idx (d*j)/n : ℕ) : ℤ) := by
    simpa only [hx] using hsum (fun i => ((idx i/n : ℕ) : ℤ))
  have hY : (∑ p ∈ P, (p.2.val : ℤ)) = ∑ j ∈ Q, ((idx (d*j)%n : ℕ) : ℤ) := by
    simpa only [hy] using hsum (fun i => ((idx i%n : ℕ) : ℤ))
  change (d.totient : ℤ) * ((P.card : ℤ)*
      (∑ p ∈ P, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) -
      (∑ p ∈ P, (p.1.val : ℤ))^2 - (∑ p ∈ P, (p.2.val : ℤ))^2) = _
  rw [hcount, hA, hX, hY]

end OMA.DelacorteMoments


namespace OMA.DelacorteMoments

open Finset OMA.S_oeis_a261176

private theorem packed_witness {n : ℕ} (hn : 0 < n) (bits grid inverse bound : ℕ)
    (hr : ∀ p : Fin n × Fin n, let x := (grid >>> (bits*(n*p.1.val + p.2.val))) &&& (2^bits-1)
      1 ≤ x ∧ x ≤ n^2)
    (hi : ∀ p : Fin n × Fin n, let x := (grid >>> (bits*(n*p.1.val + p.2.val))) &&& (2^bits-1)
      (inverse >>> (bits*(x-1))) &&& (2^bits-1) = n*p.1.val + p.2.val)
    (hc : let idx := fun x : ℕ => (inverse >>> (bits*(x-1))) &&& (2^bits-1)
      (∑ d ∈ Icc 1 (n^2), ((((d / ∏ p ∈ d.primeFactors, p) * ∏ p ∈ d.primeFactors, (p-1) : ℕ) : ℤ)) *
        (((n^2/d : ℕ) : ℤ) *
        (∑ j ∈ Icc 1 (n^2/d), (((idx (d*j)/n : ℕ) : ℤ)^2 + ((idx (d*j)%n : ℕ) : ℤ)^2)) -
        (∑ j ∈ Icc 1 (n^2/d), ((idx (d*j)/n : ℕ) : ℤ))^2 -
        (∑ j ∈ Icc 1 (n^2/d), ((idx (d*j)%n : ℕ) : ℤ))^2)) ≤ (bound : ℤ)) :
    ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
      (∀ p, 1 ≤ f p ∧ f p ≤ n^2) ∧ cost n f ≤ bound := by
  let f (p : Fin n × Fin n) := (grid >>> (bits*(n*p.1.val + p.2.val))) &&& (2^bits-1)
  let idx (x : ℕ) := (inverse >>> (bits*(x-1))) &&& (2^bits-1)
  refine ⟨f, encode_injective (idx := idx) hi, hr, ?_⟩
  apply Int.ofNat_le.mp
  rw [cost_indexed hn f idx hr hi]
  simpa only [← Nat.totient_eq_div_primeFactors_mul] using hc


set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem archived_upper : ∀ n : ℕ, 1 ≤ n → n ≤ 23 → n ≠ 11 →
    ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
      (∀ p, 1 ≤ f p ∧ f p ≤ n^2) ∧ cost n f ≤ data.getD (n-1) 0 := by
  intro n hn hbound hne
  interval_cases n
  · exact packed_witness (by decide) 1 0x1
      0x0 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 3 0x8d1
      0x688 9
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 4 0x795863421
      0x758462310 126
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 5 0x3b84b2a8887999048da1
      0x21dc12b14343ccb489a0 802
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 5 0xbbce2db208e38a183555464925cbc61
      0x365e6a458d568a143e12593d64885c0 3158
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 6 0x7c78c565d44e54a3d789c51e24321062449b12030685335a0962c1
      0x3a15c72a351e58c11f3d809b54635d4197052416934622202d20c0 10040
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 6 0x2bc478d91655ce55428f7ee72aa1eb5b08843091226612060c1834e2b16867be945d2da341
      0x2f60789d2f08067c852a5ed3094a378485c0ac4692a798d585664a014039556ae3eb4ce6c0 25464
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 7 0x5ea459604f8f976add0ac202171d32c8a28808023a0a28f3c6061a1a463ce38483138d62396aa2419126761cabf6ccdc937aad289360c881
      0x5631d07483d40938d85b7422971746fd8956818a3e5864805367c8b554e52b03a0d02f44e1e0d5a209816678b1834f530464389275209d80 58837
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 7 0x2f7b24195621d5cf8ed689b7e390cd165e2896ca8e4246597392491c2d8cb1b93661a40c78787cb4d304186141432324514480827141414fbe74108344f061bb3a9650234340a9
      0x453d20ac044902ce531d7bd3025c0a2f0c84f4e207b462b5dc618ace4b3f41ab05d25d003a2d18664dccc12c45307731019b40f9b4c28b199a1a9610250fc9bc43295121d34201 123422
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 7 0x92954d204989a2231d5d6941044c897eabd2ebae4020e4a0a673d7c56e830505191919bcb2c1860f0f0f9614596843245a5b19a417c871924951c4e4668fdd9a19b2a383938d6b4dd5136fcae2b785dd93b5c4830ec6181
      0x7c9460a8349d9c9a2d608721ac51444b010811901ba8cebe35b69544a6057a898393d06c248ca430cc93531de826f1672b7564c617e56f62467ee268475a872e3cf3c713d80d937525b96d0b145cc6405aa0cd32ac12f80 238203
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact (hne rfl).elim
  · exact packed_witness (by decide) 8 0x53650731237d195b0583718b89855f62460a324b4d410d4913770e158c69640f821a376b2639551c2a143f68346e278f114c723854283c1e2d4e750b22448870507e785a872c16790233661030904858844263213b7608806018246c3651090343860440200c0612731b816d478e6a747c575c8a457b562b61357a3a3e5d8d2e6f5229677f013d1d1f5e2f4a1725594f
      0x4260221173841c83514b2e823f866f25380b4e8a1f1a15484d763a5520275d85500f6224346c2172640c458e713d8017378106121d884c01401e19695b8f0e324f00567b5e7c047841237f1b522f3e7a2c651309593b146a5c6d331663467d8c430510574a18670d5a616b02358b533c2b07580868266e89360349746677285f447075792a547e31398d29872d30470a 733923
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 8 0x8301434f9e3107a12e177f6b973d3b138685620e5c454d679da7477a76265f93158a9a2373798b498e4c981c382a46582c16370b5392397270543f8c69426e2105a602778020a87e508414a55b8f52a408406030a0782864630a7d297b04101890483c1e964b32194a9444880c246c5a9c680f8241256f2266061236872d4e341a0d89115e339955a25174752791a9592f568d81091b7c3a579b65a36d952b356a9f033e5d1f1d7161
      0x1a628f675d590d20a15407a490380f86227e9c440b3f89731b485b80166d8287263d2c98975fa83515649e614e124c8d8353658c1d1e84710170326a0c3a9d086c3791300e51509600568a2404945c3919791017216f745a1f60a52a927f434081478e7a933ea66b34576e059b469a11727c762d09292342a35518a02b780a7b4d521c8b333b853169630345027d132841499f77885e992e254a3695273c754f1458a22f684b0666a7 1200319
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 8 0x6b89ada707318f235ba90d976571b36d0b4d0e6293b6af1a41058b956779779a37c415463482277d19bf831655211c6e8c68694ec375b925bba12caa38a52a3f9c64324b854a117358427063547ebd960a0f946f224433b084a828143c1e2dbe5f13175c886699a05078b45a8772ab39c22eb88a306090486c36984c260361a6451020c0182412a2511b09b7539e040840800c06aeba919b7a3d4f8e9202bca4ac747c575d76b19d474986b25e8d7b813a3e9f1f3ba3c143592f2952562b6a1d35b57f01
      0xa28f530d409a6475258b2e8d5138ae0259b5181d6cad2fc1235588ba6ac04486240e3c8a5c11361c832ca45d49b874a871af272d4dbd281693a950c25f57197f6b999e143201769c21152ba65aa51e8e227c56b6797094b44bc3059192a75eb78278b0454e63171f60bb580b7b2007977737083b5b2990b248807e1a4c1ba0436e0c7aab3384122a670f135487a34a039f6d81be4f0a526589068509699d478c3ebc6f9641106604953aac9b3f6198a168623d7d4272b1b931b3733934bf30aa35462600 1912928
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 8 0xa789bf3d1db71f038ed5478bc7b5c1c50149db7a573e5d919b6f7b252983953b92b13ad97cba5109944a52cd9d4376c9cb74ae0612a21bdea4b9812b178645cf733fbd3623872d0fac56d72f2e8d8a150c246c695aafe14b7d055ea15c932a7e48d8d2b41e9632ab1907bcb81c54a89046783cc864720a39da3162c47030188c28c61463a5be5f6d9f0e38e0c060a05084dc6e984c26356ad41040809c75c3cc429985371367ce9e0820b64e9ab05866aa21d1714fc2ca045bd0684d82882c33550bd36165a6b202342777414416bb79b3addf53596bd60d1aa9dd8f221197a37f
      0x8a550ea9064fce68bd7f960ad7481e7e2e27a13ab541b02ab16dd45fd165422bd254de5b9e7612bba775db36d37d101abf338bae0f9879300772e01b5ca801ab85525839b444c8343f4d027bc2b883c0c97105d89361d592df239ba33e50c324a645008188bcc6cd116f16b243afa06b2d64c74e598e0b498d263b311c6c5d661d535a86ca84288c0c32cc9720730db6ba512c35254c89b7cf80d670a214b34015469fcbdd6ec1be69563d9d4a18217a676395949a22a582c460174bc58f9c042f37da7cdc74aa087862a413915e3cac0347995709901f6ab93877ad8729d919d0 2945116
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 9 0x63a9cca611e8d4d4761da789e132191d16f12c9ac4aca611e96e9f58bb50c8e49125bead368a5ac4a37bd1a8ec2609872c96ab6d2ae533b69647b4a3780c5f4c1c956f30dbdd4c533fb38a4a47b04018be7204944511a025f20d7f0097204802006018121b06c68271d434a917a359a0820300c09024361a09c752144e032f2f0aeae10281e0b42d21d04c366105a2dd758e8e8e814140f03c16bf0fcbd4419932332b20558ba0a3203ce05415108c67fad888220ea44f8f832259c270692c0543f5518cb68f15b5cba0a1912c1e8c1c370b0420abb8aa1138b887ccb7d2e11446349b94a2c73884eebb6287d36193eb995ecf0e311269a0b3c816e944805a6056c9ccb8237a9881c37269e56ac171a0d2eef5185c5c4550bf462074ebed7eb3
      0x5598d5e063b00876b12e30976176d31044f04483084e66c1fd26203e0cc54d05b83c7c59343859480233499c1b4b139bad36c874ae814a8a17c9d418f1d8d4353fcc82f13211d6104d0057074470c0d8ad1d3a4c411440019ae72b0a518e036b14a6a033bf982355e02d6a07453a1ec034a0b4487163834b4d165895c65e4c141c89e243c4721f39a19ca92328390a6e552fcea2b2eb31d4123c8c5f0a23e8698c3f2c36c6cdf533b9f2375233ce4fd2d9482cfc4cb211e4d0c9450eef22a34de41333017ab43d3d546136b929b8e24bbc8700830bcc88824d9507afb3c3dcfcd5238514afa599c0960554a7c12771a13caade3da45aced53860c032458b8d25f13b0d422c54028464335bd16c405d1242ab05c88498b24e011921c562415c1e 4369570
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 9 0xdf8c9acc2894590c2e8e239e87a3b24a757f0187a0cfed6894590cc98e354ecb7490bc9eb362a5ce3067f30a182e2e115e8ec2f2c53cb22ca54ce6d710080808082e1147367af11adb76c2ca66567369faa11040081147301a34eb561594c2b08b2866883326500c01806018e83a40874817cc844444882c19863304812024090d95d052b875761616160850863280a0486c1b144f304b5c06797908554ff4238050f03c2d21cf82886da86a6e955dcd04e370e0a87e0f0b41e43ae8f8914f82e3c68271b94aea2a1f990145e8b597171f0d51e771a269cf041c461a4644b3841ede4a176120d0d09c6e823ab0d182a720fc644b7b26cde1f60aa49ab688c4c38464c1a4e4fa05290f64a86c6d8e5b2083988930a9317d1d55b64a4b912ab5e2a383bdda2627ac2846af1c9f606cd14ba5cafb53805c6071884d0a262f8663e0577c55a6b5
      0xba59014ea28838c9a31f2f1a214026a0fa163f5bc3d1a337cb7834555207df8ac300557d106b251f6d93f84070bb460788e1b7aa712e214800d0adf7a340e01260185a61125835d65a49480b08741381b4264fa6a190644804ba1d4238db6145a9a59508368c546ff16939f44362444526b712a4f42473410800047401e0f25b0615a226789d2a424003d9a711b0813ad8511dde31241918c4c61dbf8b6ee2b8b206785899630e126c6dcb1c641ee120949c38a0bc62c34dc163c8d62c98479920a4f5fb9072fd40914e4ec4f479103a3a3b58edc2e2d0391d5981de6567b8c0faef532ad9c8637b744a8b50c04e6411512069135045c78f65c4694a2f6a928cf153f4517a172f9455c6631b24920b61c09f06a53b3098134894810235806572966b910f8aa1ea28a60661465502b360295ecb739645c54609d86e9b74031a40474a65d40e 6338678
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 9 0x51b05a6df358ecec1f939e96f311e8adc6e980c654ec533895ad41588f8baf44da04acd714bbe0f1b569959d35019bdd8b98bc0e04ac6c9eca4cd86c94c22f654bc94eb049f1753607829eca40ccb40b332cb0a468d4a379e6f8438b5c24b7d414fa5748874a6b285c26501b28a88281e4b19064ae911d0751f1abe4bcbc8d0486d448716a58bd9d9a5d0af11b2d4c6a4fcf80c2436361683c641f9a43f23055ea0727a79dad4060612048781e1f918460aa4c93310c404c99e022003090280a0285415070a56244c1d3f43356182040300c140701c18d296e1b838e61b9cc868e8e04080cc993fe3aea84210c71473b3e84a123c19b6044c99954e49c27208c3214d1149a228b906fe494911110559c97c4e5820a22b65c1709a173f92624da19910ab30683b8ea5816104425b7ecdd66899538a5c2226260be681a42a3c16794ac17395aa54da978b4ea86261c9dc4e1a42a3cf2f187cf57ec738a2d3a119084dbaf75db45520d72bee2a01
      0x68074db2c4424184124fb2c3c24318da091c2f3f0ef382042862fe66898668472ced4b0e2b3e5b60b4db6052753dc81a7325445c3e01382488a4d2a04d9f0f46b9c54e639c84d4ee30c5a2b334e9d8b03754809ded67a02202b5943d44e1455c887cb18cc20e934649bd0003324d464f143d01ec09419a489135f4925a8e5850572061f9ba3b103c31a16a05d8410b3049981f54245044a2cc6a01e0b1825ce498235e8d5d12b27b21b91f8a14cca054bcc58a948050dc46c4d30d640d3149cb86717081be227ba90aeeb56858f8f853838ba342abcd1e17391649d264591d74ed8344a74155506a7a3d6d1f8a40f4346904215fcfd88ca164bccd1e6f1c5470d448b5ab29250e19cfb1e3b24a414b3a622e34cacca04917bc21246561ad6e5b211f4be3a3cae255375e4f9b21b4a9fda2d71590dbaa24e430b4f21dcd94d234c064392e6031c6039464f1c0ea40b9030ff5712050b670829a40c3d40d22045789605074f2d182fd3446d4200 9053512
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 9 0xb569b94d66117b0a4603a4846434309da5e3078ccf57edf749c5ad4146c0c4433260e44c774281e1b1ba5b04ce257154cbceb04911325555d96145f6ebde4b51629b59d3537af2341b33262ac72770fc2a9318d5eb6656d51c952da6bcd1132983917b1d5f310c40e6883492ca97a5172de28c4198aa7f9f85526af9d622bb2d8ad24db40ca23e3651512a8fc2a0e1d41c272d84ea92c95a48ac81048486c6c21ea0a89d9a538687a8d2a4b285d92b00606060909087380e0d29c34186e71186852f93db5dec2018482d0b42d4611929234d1344126809da525252100c0303c0f02d8431abd0431a0a3c8f29a9a98cd044008140500f258e14252884afa1515424f4f4f0093e0841450500f25ac0b06e29458210b4ad67668b27da9625757028c83212e28583733c6ef23ca2e5d12352c5d857740281f17192e1155989b65fa0b4b8d69cfe3b425e874913e174cb7d171cc453985eba8953caa75065bc9c750c489f26c5d3e8645d5599d852a7f4e8ee8d5a3d326631c6a8f9373f02bee1f37b3b1dc68351ab47a430ea1a9e8eb191c3eef80c567201
      0x15a5a84ce1366701cd8263cbed3a3935474405066c7a4a2876cf9a3306c82493174ad0d155f534684286775710f504806101564135c6a01618505b2c5709e281d89c1cbb18469c86cb0790c9f93170d84875d5b3c533100e512535759150de023293cb8f9810558f451833e6a464fd60687e4e539be03493fc904d760587ebc214c972d322c58c1595101246a92ccf1d3532bb007b66890467e8c6355209333bbd2364e6daeaa21b36d9d890b6118a5a9480902101e340493d2f87306c542525561f11953e08305290cdcd685a1c5a05a3c220d60e704de00e46c0dd2c765383dde85479b906236a8655b399312cf42583481ea2f64260114f58978a2388ab6815474584134f352891fc2b172ec3e5f50d208efa220ee495262cacc72e6e594b6d66a5064f1c33a6e1b6451cd27a2c1f3dd66e332161c53875a5d51033e211ceaba599a3309648195e3c9d03112ac48c88340d47088634a75185e04a69530a71f5bd8c52a03abd9fabd3eb9693406eafe9a745c014f60b744a17c2a650e8e72134d6dbd5e3f956190a65930ad3b49d19981740d815400 12622814
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 9 0xc6e16ff7bba8d6d213b9a16875718bdc0f21b7d9ec35dadd45067f7f1a93e3984c282a62070ccee2208d2e7b399b9b60d89becb44cab2fe3d2699b2bb888d12db766725328ae8e038fb527c721f8724cc4333d622b62aa85531b33b6a5e81c182499565e8ab1132afa20ea2313d4b0e0d35b2a6b496b86d30e48e9f870cc883fed8aaa1069761714b38acac813ce60bebd3f0a869755509ce71a5d89b2b6b504f771ac145457c382a276d223271a0684d33c8a8f1794949037b0da886c43d41c08c9c61a68c341478822ea9a359b1aa404848d824438b518af4a60914c0a28b8fd711797978a68303090905a1682dc63195e63acd15967338c8cdeeb6f01860c0303c0f0e18421085705c39ad77912be70894940420180a0078792cb0529b8a516085e47930b08954c5cdc9004050143209625ac0b06e898dc2c0b29df94d0bb25b81020ba0a19064bbd715d05912467f195fe0a2cb25bbd2c5175d3e0280f7d0c9d0742b8e83b1560966d53a3d2c5d8042e9f26cd9051f4335502e398f0f45ad53b2e891da62db920fa789b8e431934fc53161b0780bed2e3da751acc9293db5db8b6ad8d0d5a21bc5dee972b8d12a751acc76490107d3c4f474a88e9556b7da601
      0x40d787d8f5d87057649acb5c58e4ececc4cb4c634ed637e6321ea0621ae0d8b37e1d0d00525fce41e8ea849b895f5f8435b39868bb7d49ccd9f7c355ec30b77fe1270408536e5d7a730b046c3445a925286bd4444b674e1637024b9969b6918be4996871d9c8b2970d56683588cf471624a4100cce4d87e935419ac8cf805fd3dbd2317d01b06468170c250661ec6f458f8f1a429171d2e573538a2ca6866bb226274cc7aeec887098ae9e2d609d7462f4491a1655056b41d24ac216142ac214413920498ea8728095f56488d27c446a49e061ba7005f1587abca2cd9902d6542d368f5742aa4381144f5618e213762c64b6875197e883a5e838c04a3f2e4d2038a58239417d040ea907683dfb4241dd412397b0c1e75c9289500044e5744066603c00eda720ed94119939c3386535e5bf3c42de2444223404968c54db46d312a2d298b37dac4f966744aeed0c7a4fe8f53362e2e08b55d7d8c4764d5da24e3e94e2b43869dddcfe4102213059c9fd120c69815eef1ac85d4add4252c64244a834a574909e9d58a83db8ad8356bbdb8bc47d4a6d17374bec29f6acc2d88e380292c51a549a344160c60f3712ce21ad6b4d162df2c611e0873a38e055c3f245401600 17359779
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 9 0x151c6a5566a75690cda676700856c235984ca59b3ebeff6f9ca758ea324d9a9d5a6d51e6ad6a0c8d94b2149fdf6efd8ad52e47c74aa8c8664ed33856d6613285297bf9c47141d6d8ad3b54e91c926dc3008d75633502a4b21ee177d830d60ebfc569a5d4f6ac936d92d75620548c1dc5a86aa9e262c8b60df93d63b6c73540808400419a033db513e84a7cbda14493f04ed9e1bdbd4d07901018018060192dbc2f1d68d890bc4b8b25252500a0a0a280c0304809024093ce35a78fe6c76537cd32e57067e78a0a0780b521b06c5114451b13b2e676532e4b8b84545191900f1e2d10e43e54d8367406c132758e7c5c4573566ee644b4b078b470540e038915715c74a480c2e73818c9f51025e61c25a8c69150fcbd2f766918295c74050c9f51154a13326560af231a53b2a1f855747c5b9e99dc3e5c88aa7f99a61b85842319a09c1a7101c1faeb2cb73d40445a950a66f8e46e52908c6233413926626e4f91765876c3b52a8cd7c9837162acaf8261a52eaafcd92615989747ba508bf4be4c8e9c9dca5214d18668b63d4ea62d90fb57338dc868626bb44c58abb2e0504637393a220e4dde5b21fbaba723255dcaf44373bd16158f4d08c68b69fd5c62079ed766ee5d184da2390b3cad6218f6b483521396f26df71c3f33b78cbc62b69059e5baf742a3c9a1aaaaa41a0186e16f74b
      0x8250052ba7cc3304af8f8269ab61ec19569290a0c52c4686309c733c4e39a14a8c2c4a8815652992aeec0866b83d7a0d317b74ec92c7524ca9ce402c155e724a986969d6846805864295b849e3f563f61b5686691554b2d886ee1078e9f3c4bb5d31fe7d5a1bd662a6b5eb38e2ad0b8ea075c54c39b86d5833b348700114d3ac66b1236811456f978e8be802b9bac2eda34d8a4dd992f1516a6b50dfec32c6f0eb147190ba1083caf659ae528d44c3e63a514e2a1363a02a2117b13a4e4566059e003b95a46b3f4f596cebf39b3eb292a328efc66626459b0f55832845a54c58441283e40c3387f4a4e03e7591dc6284605efac96d8626a0d45dcf364181dc3315faade162254342f5f6e5b1ff2b877ae85117941977594f8e590f2c2950ed2cfa7c250618e6e6d728e74f9d1abb3b7931480662ed1f660b6682028f844fa9ba24290c668e3c635bfb6911b6e8c08282aeb2859541ef3b5cbbf100b44dec936d98e495cba40da9260e790ddf8596a340c57c6ccd8efb176eaea89a2e6c145a970120b1aa8d9967a6a7c86991a83b2fb087b57c43010084ce88c093232e479f8ce310ee452ec8be1d9925cac696ec457a246c0e1d966189e99c2d97c99cb0626eb55b938f06ca1258c0c92220a2901e67e4c3a810bb97344466c8f89a2e67a3ccc88059683e40e9a40b286bcb8b4b5c04 23503546
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 9 0xdbf3546bf59ad5824fc111c9202388d4dae363b7d5ba587eef1aa77494c5f7eb35a93c8e4938aa6dae363b7c6762f4ebb91e4b94b3d2a3299f38bb6bb5aadbe21aa8ecead628ca6b9ec55ded3e5539650b2f58e791c9242409b4ce4d594d683185077578f7b4dbdcfd9298bc46f6b55b6d43513f94d6505852a4a9fc77e23b2c5d8ebeb5e235a708022e73eeeb37092fc4bfa2c8b1e9ea4ef4ec588140f1010200800601b35485214a47bf8922487315bd26dc320a0a0a140606006018e83a1ec743ddf742294332619927d12cc99050078786016892455c57246e23acda769f9d3eae2e1776425a58f0f04812048096cf5d585615faf3a02864b88ae64533ce1e11e2d05ad8360d83628c1604d72b0745c73735659f30e41c1c1c05a4390f95a2289e7288fe0d022bd59157c98be392bd18d22a2a1b8d05816196b96f1bc94e1cbbabdb26474e510ab231a4547e3729508c6162e81ba682495c50b97e85e357d508d981c4ecfd7a9c75108c6e8be196b937a5f6a26d4aa9568866620d22a82619a09c7510a6cba3e4ffb22509a84730ac7bfc39329344d7bce37294d02c94c5e5a5d01ec6d3872a91047dc33313963f4130e684eaff90c69bbc8f83f339bd0d0a22773d6cba2a2ee7036c738d0ebb2b5887c39786d9f32fb90cac66fd3126527c75b445351ed6859e503aa806ff51b0e175e113bbdda20edd5d82a411b8684ed9c99e64b4be0f3e73a3efdee360718d5dbabb2d936a4a947834176f8cc1eb701
      0x2f2b2e8458984f1567343130485adc26dec5516eb689f9d858f1e2819973fb7758e37eb0d5b1dfe17745337b8865738464e6878f0099ca438906e7d8a61a33bdb6f0297bfdb313d069850a13567e1e031cc9c7ea2415411198e4be06e61b8961ff7dcd5bec34d63491b11c2ab2b7bb64d9f0b791366b849485bb7460458c5ada597218c8128baf2611f8c6d7e90b8e51c366ab42b6717dabb9920074eee860397e2f55704122c68c773cb3c28617346a86a7664f719595b7aa021ad1a3cca9a10155195d139230960f948765918c718a8faf07370574f619cbd364a3f8937c68c2cc046da036a1cac3a2811ea96366073dcc4398e7101965c00b1ef6478c1ea00aa9fac43c5d9025fb14f09a7252ae384638b8a684a7aeb8dc117cb9d12ddfb66b753850074f49920d5d6b3801c7d3d321adbf6817a2546bb7516649a7723328bf4d41bb3318af3dd9ff81b279c2031109c8d51c6fde73f7f3b7266aae47d185a552c08697336476a7f85c48295df78b1e461706a3a6c26a2d77640e787228881f89835f582094a4a396665550e34c6ddaa5d94b1b43cdebc1a7f09ee6499c3c183d77526cefd57ce9354913aef0cfa596974778e942bb36708282df9b55b429e66b5e72a9cf7a0f70c00a61cb963d98876952da355251420ab190b55f94dd640815387df1d6250f6880f9ef25e3273a3712134a10753084931a4a846ab96654f23ead03d069e2bc6421a1a0e1e28b5d604806a9816b2b2b5042a507ca9bfb02e 31347788
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact packed_witness (by decide) 10 0x10d4e4c7394ef3a47f1ac6d3682b388291c51220c2f2248b5fd916c5d343cdf2d4e313dca779d23594151c5254d066259b4594e29c97665b777cc5305016f98e718fe5f5b4158817107b8305e235a17d52e094956ede734cb314e025a89e3b5fc6b0ac29183525712f1a77644a7152a4e89d7acbf41d8a608a63e53c4b51f56102520f65e11a3ac9470c6f6fdd728df33c5a683966530047c9da35ccd811ec019d64a1033794d2e6057a5462b4fb7897e1a89f62ddd020206b99a03012819bc5c8f31441b0259781d5a0d5f62dd9f351a84f840800c00c01809036289e65c0b82285c0b8038443d1e9733d1e85b8102010060060240481b1442c1424519e284cf114170ec762c4ec76162054e07003f1f9206c0d858108161e34a42c7e8163f4026acc942592070381c054541f85e8bd4d210630843184218de43c8792199d4c50c038c46202a500a8780fc5a1957389a39dcc564e60856b78443755246d86224d266e450280f01e0b4439b8529c84c156136011cc0b248db49d1c6a9d057028460d26903c168874e0dc7bca5390982ada26d48e7fcd555ce82b9ea8288c6413b7082d68181750ea1b95f1c84c0e4d1125f153c311d0f5414461a4c84b01e662083409c5f18f429ad478264ac4701d6d67057659b30515e834963856c331864c8681391d1d43723d69454ce58c3a6112208df05d1f4191dc441fe4111172cbe5d8857b98704d1919cc24d4cb651b23e0af3e84b595542d86630d130d0277ecbb3ddf746d3d0760348c915900a2e8325dcee71c883fc82265db5485f50dc17f52552c61329e54bcd91f1367451703caa1114516dba0cc1a2a5a3726094cd51574652c9f942c3e26c5d1f53f1dda955422104dd03585695cd82d3756d6159d6f1641f6f4057b4195e60f64c55484115d57b635af73c01
      0x1594700a66c977541731c2e2a9715e58a64c58720e859ccd1f0457105f4b4284805c5b9d12019e65cb6208d51d40d649b532189551cc5804045930614fd425e37cd801f84a659bb4f5a0640fb2fdfa7c83b3800141418408797d02f3b04f775b975da330c464e5a177c0f5e1cd0d0f53b9e43e4cf7689a1b1fb4d4025f4a470d29384205a9bc6701936c30341d23056c51912275ea5f1e52ad7226d061b409499fc314a67780346d816c9eb434742481a215c06c4c053dfd611db29c0447c0b69c511dc05205565ddbe57c1254c9e250fe71c8a41c1366867154874f0144ccbc2602b37c155c1016accb3a81f199ed1242c484b57a18c664433b5bf6a5ef6203652847521f042c225a45a6b8c46de0f35c160f06f4742d245113ac3f741ad2b4a16e12f63ce33d8443e857210074d9ac28c8e3885b698723743a7a48951c628087a1f5f93be1044027295274c9b37b0b11ed8e6a9e05404d7712b421861a5af1ac5d6a0b2555764559d3ca0c141c54f9a52fa0b329034020d34df6814954e9f86341c358e481c3e4d1957c4cc5adcb370b82a5442219424c6e105282ba0e465e2438631c1e1599b41e11e6f45e14d8b5796d195f73c1ca0a53f5246a32587708d10e031429e76c0d47059f585453cd82719b62a0254104b349e6259ce690f7394565348b339d3319fe575ff138d844c7646a01131d85460a4dc230f5d655d143c4215008d2cce72ee0348da22f60852e0960caf240711902a1fd173e042538487502457035364114c49c76408489c97b9753d1f523ce92e8686e8b7530a02c1430dcfc4601d5a1380995836941218b94908c5896f18433148b45960056cc24ba064320437860289cf58c83078ff5f8102b059495740c80c591424b13b264735e8065483943c1b5ece6151735fc9f6440e6615a4a800 41161317
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.DelacorteMoments

namespace OMA.R_oeis_a261176_R2

open Finset OMA.S_oeis_a261176 OMA.DelacorteMoments

/-- An order-11 arrangement reaching the entry in the table. -/
def H1 : Prop :=
  ∃ f : Fin 11 × Fin 11 → ℕ, Function.Injective f ∧
    (∀ p, 1 ≤ f p ∧ f p ≤ 11^2) ∧ cost 11 f ≤ 429467

/-- Simultaneous lower bounds on the centered moments of the divisor classes. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 23 → ∀ f : Fin n × Fin n → ℕ, Function.Injective f →
    (∀ p, 1 ≤ f p ∧ f p ≤ n^2) →
    (data.getD (n-1) 0 : ℤ) ≤
      ∑ d ∈ Icc 1 (n^2),
        let P := univ.filter fun p : Fin n × Fin n => d ∣ f p
        (d.totient : ℤ) * ((P.card : ℤ) *
          (∑ p ∈ P, ((p.1.val : ℤ)^2 + (p.2.val : ℤ)^2)) -
          (∑ p ∈ P, (p.1.val : ℤ))^2 - (∑ p ∈ P, (p.2.val : ℤ))^2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261176.main := by
  intro eleven lower n hn ht
  obtain ⟨f, hfi, hfr, hf⟩ : ∃ f : Fin n × Fin n → ℕ,
      Function.Injective f ∧ (∀ p, 1 ≤ f p ∧ f p ≤ n^2) ∧
        cost n f ≤ data.getD (n-1) 0 := by
    by_cases h : n = 11
    · subst n
      exact eleven
    · exact archived_upper n hn ht h
  let costs : Set ℕ := {c | ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
    (∀ p, 1 ≤ f p ∧ f p ≤ n^2) ∧ c = cost n f}
  have hfmem : cost n f ∈ costs := ⟨f, hfi, hfr, rfl⟩
  change sInf costs = _
  apply Nat.le_antisymm ((Nat.sInf_le hfmem).trans hf)
  obtain ⟨g, hgi, hgr, hg⟩ := Nat.sInf_mem (s := costs) ⟨_, hfmem⟩
  rw [hg]
  have hl := lower n hn ht g hgi hgr
  rw [← cost_moments n g hgr] at hl
  exact_mod_cast hl

end OMA.R_oeis_a261176_R2
