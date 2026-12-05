import OMAStatements.S_mo_455229

/-!
Disproof of mo-455229. The claim fails in the affine plane over a non-commutative division ring.
Model: `K × K` for a division ring `K` (left scalars), lines `{p + u • v}` with `v ≠ 0`. This is a
Desarguesian affine plane. In the quaternion plane take `o = 0`, `a = (1,0)`, `b = (0,1)`,
`a' = (i,0)`, `b' = (0,i)`, `x = (1-j, j)`, `y = (1-j, j*i)`, `z = ((1-j)*i, j*i)`. All hypotheses
hold, and `o, x, z` collinear would force `i*j = j*i`.
-/

namespace OMA.P_mo_455229
open OMA.S_mo_455229

variable {K : Type} [DivisionRing K]

/-- The line through `p` with direction `v`. -/
def Ln (p v : K × K) : Set (K × K) := {q | ∃ u : K, q = p + u • v}

/-- The lines of the plane `K × K`. -/
def Lines (K : Type) [DivisionRing K] : Set (Set (K × K)) := {l | ∃ p v, v ≠ 0 ∧ l = Ln p v}

lemma mem_self (p v : K × K) : p ∈ Ln p v := ⟨0, by simp⟩

lemma mem_Lines {p v : K × K} (hv : v ≠ 0) : Ln p v ∈ Lines K := ⟨p, v, hv, rfl⟩

lemma rebase {p v q : K × K} (h : q ∈ Ln p v) : Ln p v = Ln q v := by
  obtain ⟨u, rfl⟩ := h
  ext r; constructor
  · rintro ⟨w, rfl⟩; exact ⟨w - u, by rw [sub_smul]; abel⟩
  · rintro ⟨w, rfl⟩; exact ⟨u + w, by rw [add_smul]; abel⟩

lemma redir {p v : K × K} {c : K} (hc : c ≠ 0) : Ln p (c • v) = Ln p v := by
  ext r; constructor
  · rintro ⟨w, rfl⟩; exact ⟨w * c, by rw [mul_smul]⟩
  · rintro ⟨w, rfl⟩; exact ⟨w * c⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩

lemma eq_of_two {p v x y : K × K} (hx : x ∈ Ln p v) (hy : y ∈ Ln p v) (hxy : x ≠ y) :
    Ln p v = Ln x (y - x) := by
  rw [rebase hx]; obtain ⟨u, rfl⟩ := hx; obtain ⟨w, rfl⟩ := hy
  have h1 : p + w • v - (p + u • v) = (w - u) • v := by rw [sub_smul]; abel
  rw [h1, redir]
  intro h; apply hxy; rw [sub_eq_zero] at h; rw [h]

lemma aux (z1 z2 i v2 β w1 w2 : K) (h : β * (w2 - w1 * i * v2) = z2 - z1 * i * v2) :
    z2 = (z1 - β * w1) * i * v2 + β * w2 := by
  have h1 : (z1 - β * w1) * i * v2 + β * w2 = z1 * i * v2 + β * (w2 - w1 * i * v2) := by
    noncomm_ring
  rw [h1, h]; abel

lemma span2 (v w : K × K) (hv : v ≠ 0) :
    (∃ c : K, w = c • v) ∨ ∀ z : K × K, ∃ α β : K, z = α • v + β • w := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  by_cases h1 : v1 = 0
  · subst h1
    have h2 : v2 ≠ 0 := by
      intro h; apply hv; rw [h]; rfl
    by_cases hw : w1 = 0
    · subst hw
      left; refine ⟨w2 * v2⁻¹, ?_⟩
      ext <;> simp [h2]
    · right; rintro ⟨z1, z2⟩
      refine ⟨(z2 - z1 * w1⁻¹ * w2) * v2⁻¹, z1 * w1⁻¹, ?_⟩
      ext <;> simp [h2, hw]
  · by_cases hd : w2 - w1 * v1⁻¹ * v2 = 0
    · left; refine ⟨w1 * v1⁻¹, ?_⟩
      ext
      · simp [h1]
      · simpa using sub_eq_zero.1 hd
    · right; rintro ⟨z1, z2⟩
      have hb : (z2 - z1 * v1⁻¹ * v2) * (w2 - w1 * v1⁻¹ * v2)⁻¹ * (w2 - w1 * v1⁻¹ * v2)
          = z2 - z1 * v1⁻¹ * v2 := inv_mul_cancel_right₀ hd _
      refine ⟨(z1 - (z2 - z1 * v1⁻¹ * v2) * (w2 - w1 * v1⁻¹ * v2)⁻¹ * w1) * v1⁻¹,
        (z2 - z1 * v1⁻¹ * v2) * (w2 - w1 * v1⁻¹ * v2)⁻¹, ?_⟩
      ext
      · simp [h1]
      · simpa using aux z1 z2 v1⁻¹ v2 _ w1 w2 hb

lemma par_same (p q v : K × K) : Parallel (Ln p v) (Ln q v) := by
  by_cases h : ∃ r, r ∈ Ln p v ∧ r ∈ Ln q v
  · obtain ⟨r, h1, h2⟩ := h
    left; rw [rebase h1, rebase h2]
  · right
    apply Set.eq_empty_of_forall_notMem
    rintro r ⟨h1, h2⟩; exact h ⟨r, h1, h2⟩

lemma dir_of_par {p v q w : K × K} (hv : v ≠ 0) (h : Parallel (Ln p v) (Ln q w)) :
    ∃ c : K, w = c • v := by
  rcases h with h | h
  · have h1 : q ∈ Ln p v := h ▸ mem_self q w
    have h2 : q + w ∈ Ln p v := h ▸ (⟨1, by simp⟩ : q + w ∈ Ln q w)
    obtain ⟨u1, h1⟩ := h1
    obtain ⟨u2, h2⟩ := h2
    refine ⟨u2 - u1, ?_⟩
    rw [sub_smul]
    have h3 : w = (q + w) - q := by abel
    rw [h3, h2, h1]; abel
  · rcases span2 v w hv with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨α, β, hz⟩ := h1 (q - p)
      have h2 : p + α • v ∈ Ln p v ∩ Ln q w := by
        refine ⟨⟨α, rfl⟩, ⟨-β, ?_⟩⟩
        have h3 : p + α • v = q - ((q - p) - α • v) := by abel
        rw [h3, hz, neg_smul]; abel
      rw [h] at h2; exact h2

lemma inj_param {p v : K × K} (hv : v ≠ 0) {u w : K} (h : p + u • v = p + w • v) : u = w := by
  have h1 := add_left_cancel h
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd h1 hv

theorem affine (h3 : (1 : K) ≠ -1) : IsAffinePlane (Lines K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    refine ⟨Ln x (y - x), ⟨mem_Lines (sub_ne_zero.2 hxy.symm), mem_self _ _, ⟨1, by simp⟩⟩, ?_⟩
    rintro M ⟨⟨p, v, hv, rfl⟩, hx, hy⟩
    exact eq_of_two hx hy hxy
  · rintro L ⟨p, v, hv, rfl⟩
    refine ⟨p + (0 : K) • v, p + (1 : K) • v, p + (-1 : K) • v, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
      ?_, ?_, ?_⟩
    · intro h; exact zero_ne_one (inj_param hv h)
    · intro h; have h4 := inj_param hv h
      exact neg_ne_zero.2 one_ne_zero h4.symm
    · intro h; exact h3 (inj_param hv h)
  · rintro ⟨p, ⟨v1, v2⟩, hv, h⟩
    by_cases h1 : v1 = 0
    · have h2 : p + ((1 : K), (0 : K)) ∈ Ln p (v1, v2) := h ▸ Set.mem_univ _
      obtain ⟨u, hu⟩ := h2
      have h4 := congrArg Prod.fst (add_left_cancel hu)
      simp [h1] at h4
    · have h2 : p + ((0 : K), (1 : K)) ∈ Ln p (v1, v2) := h ▸ Set.mem_univ _
      obtain ⟨u, hu⟩ := h2
      have h4 := congrArg Prod.fst (add_left_cancel hu)
      have h5 := congrArg Prod.snd (add_left_cancel hu)
      simp [h1] at h4
      simp [h4] at h5
  · rintro L ⟨p, v, hv, rfl⟩ x hx
    refine ⟨Ln x v, ⟨mem_Lines hv, mem_self _ _, ?_⟩, ?_⟩
    · exact (par_same x p v).resolve_left (fun h => hx (h ▸ mem_self x v))
    · rintro M ⟨⟨q, w, hw, rfl⟩, hxM, hd⟩
      rw [rebase hxM]
      rw [Set.inter_comm, rebase hxM] at hd
      obtain ⟨c, rfl⟩ := dir_of_par hv (Or.inr hd)
      apply redir
      rintro rfl; exact hw (zero_smul _ _)

lemma through {p v o a a' : K × K} (ho : o ∈ Ln p v) (ha : a ∈ Ln p v) (ha' : a' ∈ Ln p v)
    (hao : a ≠ o) : ∃ c : K, a' - o = c • (a - o) := by
  rw [eq_of_two ho ha hao.symm] at ha'
  obtain ⟨c, rfl⟩ := ha'
  exact ⟨c, by abel⟩

lemma indep {p v o a b : K × K} (ho : o ∈ Ln p v) (ha : a ∈ Ln p v) (hao : a ≠ o)
    (hb : b ∉ Ln p v) {s t : K} (h : s • (b - o) = t • (a - o)) : s = 0 ∧ t = 0 := by
  have hs : s = 0 := by
    by_contra hs
    apply hb
    rw [eq_of_two ho ha hao.symm]
    refine ⟨s⁻¹ * t, ?_⟩
    rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hs, one_smul]; abel
  refine ⟨hs, ?_⟩
  rw [hs, zero_smul, eq_comm, smul_eq_zero] at h
  rcases h with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h) hao

lemma par_vec {a b a' b' : K × K} (hab : a ≠ b) (hab' : a' ≠ b')
    (h : ParThrough (Lines K) a b a' b') : ∃ r : K, b' - a' = r • (b - a) := by
  obtain ⟨M, ⟨p, v, hv, rfl⟩, M', ⟨q, w, hw, rfl⟩, h1, h2, h3, h4, h5⟩ := h
  rw [eq_of_two h1 h2 hab, eq_of_two h3 h4 hab'] at h5
  exact dir_of_par (sub_ne_zero.2 hab.symm) h5

lemma key {P Q : K × K} {m l r : K} (h : m • Q - l • P = r • (Q - P)) :
    (m - r) • Q = (l - r) • P := by
  rw [smul_sub, sub_eq_sub_iff_add_eq_add] at h
  rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, h, add_comm]

theorem desargues : Desarguesian (Lines K) := by
  rintro A ⟨pA, vA, hvA, rfl⟩ B ⟨pB, vB, hvB, rfl⟩ C ⟨pC, vC, hvC, rfl⟩ ⟨o, hoA, hoB, hoC⟩
    a a' b b' c c' ⟨haA, haBC⟩ ⟨haA', haBC'⟩ ⟨hbB, hbAC⟩ ⟨hbB', hbAC'⟩ ⟨hcC, hcAB⟩ ⟨hcC', hcAB'⟩
    hab hbc
  rw [Set.mem_union, not_or] at haBC haBC' hbAC hbAC' hcAB hcAB'
  have hao : a ≠ o := by rintro rfl; exact haBC.1 hoB
  have hbo : b ≠ o := by rintro rfl; exact hbAC.1 hoA
  have hco : c ≠ o := by rintro rfl; exact hcAB.1 hoA
  have hab1 : a ≠ b := by rintro rfl; exact haBC.1 hbB
  have hab2 : a' ≠ b' := by rintro rfl; exact haBC'.1 hbB'
  have hbc1 : b ≠ c := by rintro rfl; exact hbAC.2 hcC
  have hbc2 : b' ≠ c' := by rintro rfl; exact hbAC'.2 hcC'
  have hac1 : a ≠ c := by rintro rfl; exact haBC.2 hcC
  obtain ⟨l, hl⟩ := through hoA haA haA' hao
  obtain ⟨m, hm⟩ := through hoB hbB hbB' hbo
  obtain ⟨n, hn⟩ := through hoC hcC hcC' hco
  obtain ⟨r, hr⟩ := par_vec hab1 hab2 hab
  obtain ⟨s, hs⟩ := par_vec hbc1 hbc2 hbc
  have e1 : m • (b - o) - l • (a - o) = r • ((b - o) - (a - o)) := by
    rw [← hm, ← hl]
    have h1 : b' - o - (a' - o) = b' - a' := by abel
    have h2 : b - o - (a - o) = b - a := by abel
    rw [h1, h2, hr]
  have e2 : n • (c - o) - m • (b - o) = s • ((c - o) - (b - o)) := by
    rw [← hn, ← hm]
    have h1 : c' - o - (b' - o) = c' - b' := by abel
    have h2 : c - o - (b - o) = c - b := by abel
    rw [h1, h2, hs]
  obtain ⟨f1, f2⟩ := indep hoA haA hao hbAC.1 (key e1)
  obtain ⟨f3, f4⟩ := indep hoB hbB hbo hcAB.2 (key e2)
  have hln : n = l := by
    rw [sub_eq_zero.1 f3, ← sub_eq_zero.1 f4, sub_eq_zero.1 f1, ← sub_eq_zero.1 f2]
  refine ⟨Ln a (c - a), mem_Lines (sub_ne_zero.2 hac1.symm), Ln a' (c - a),
    mem_Lines (sub_ne_zero.2 hac1.symm), mem_self _ _, ⟨1, by simp⟩, mem_self _ _, ⟨l, ?_⟩,
    par_same _ _ _⟩
  have h1 : c' = a' + ((c' - o) - (a' - o)) := by abel
  have h2 : c - a = (c - o) - (a - o) := by abel
  rw [h1, hn, hl, hln, h2, ← smul_sub]

open Quaternion

/-- The quaternion `i`. -/
def qi : ℍ[ℚ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def qj : ℍ[ℚ] := ⟨0, 0, 1, 0⟩

lemma one_ne_neg_one : (1 : ℍ[ℚ]) ≠ -1 := by
  intro h
  have h1 := congrArg QuaternionAlgebra.re h
  norm_num at h1

lemma qi_ne_zero : qi ≠ 0 := by
  intro h
  have h1 := congrArg QuaternionAlgebra.imI h
  simp [qi] at h1

lemma qi_ne_one : (1 : ℍ[ℚ]) ≠ qi := by
  intro h
  have h1 := congrArg QuaternionAlgebra.re h
  simp [qi] at h1

lemma not_comm : qi * qj ≠ qj * qi := by
  intro h
  have h1 := congrArg QuaternionAlgebra.imK h
  rw [Quaternion.imK_mul, Quaternion.imK_mul] at h1
  norm_num [qi, qj] at h1

end OMA.P_mo_455229

open OMA.S_mo_455229 OMA.P_mo_455229 Quaternion in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455229.main) := by
  intro h
  have hA : Ln ((0, 0) : ℍ[ℚ] × ℍ[ℚ]) (1, 0) ∈ Lines ℍ[ℚ] := mem_Lines (by simp)
  have hB : Ln ((0, 0) : ℍ[ℚ] × ℍ[ℚ]) (0, 1) ∈ Lines ℍ[ℚ] := mem_Lines (by simp)
  have hL : Ln ((1, 0) : ℍ[ℚ] × ℍ[ℚ]) (-1, 1) ∈ Lines ℍ[ℚ] := mem_Lines (by simp)
  have hL' : Ln ((qi, 0) : ℍ[ℚ] × ℍ[ℚ]) (-qi, qi) ∈ Lines ℍ[ℚ] :=
    mem_Lines (by simp [qi_ne_zero])
  have hN : Ln ((1, 0) : ℍ[ℚ] × ℍ[ℚ]) (-1, qi) ∈ Lines ℍ[ℚ] := mem_Lines (by simp)
  have hdisj : Ln ((1, 0) : ℍ[ℚ] × ℍ[ℚ]) (-1, 1) ∩ Ln ((qi, 0) : ℍ[ℚ] × ℍ[ℚ]) (-qi, qi) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro r ⟨⟨u, rfl⟩, ⟨w, hw⟩⟩
    have h1 := congrArg Prod.fst hw
    have h2 := congrArg Prod.snd hw
    simp at h1 h2
    rw [h2] at h1
    exact qi_ne_one (add_right_cancel h1)
  have hAB : Ln ((0, 0) : ℍ[ℚ] × ℍ[ℚ]) (1, 0) ∩ Ln ((0, 0) : ℍ[ℚ] × ℍ[ℚ]) (0, 1)
      = {((0, 0) : ℍ[ℚ] × ℍ[ℚ])} := by
    ext r; constructor
    · rintro ⟨⟨u, rfl⟩, ⟨w, hw⟩⟩
      have h1 := congrArg Prod.fst hw
      simp at h1
      simp [h1]
    · intro hr
      rw [Set.mem_singleton_iff] at hr
      rw [hr]; exact ⟨mem_self _ _, mem_self _ _⟩
  have ho : ((0, 0) : ℍ[ℚ] × ℍ[ℚ]) ∉
      Ln ((1, 0) : ℍ[ℚ] × ℍ[ℚ]) (-1, 1) ∪ Ln ((qi, 0) : ℍ[ℚ] × ℍ[ℚ]) (-qi, qi) := by
    rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    · have h1 := congrArg Prod.fst hu
      have h2 := congrArg Prod.snd hu
      simp at h1 h2
      simp [← h2] at h1
    · have h1 := congrArg Prod.fst hu
      have h2 := congrArg Prod.snd hu
      simp [qi_ne_zero] at h1 h2
      simp [h2] at h1
      exact qi_ne_zero h1.symm
  obtain ⟨C, ⟨p, v, hv, rfl⟩, hoC, hxC, hzC⟩ := h (ℍ[ℚ] × ℍ[ℚ]) (Lines ℍ[ℚ])
    (affine one_ne_neg_one) desargues _ hL _ hL' hdisj (1, 0) (0, 1) (qi, 0) (0, qi) (0, 0)
    (mem_self _ _) ⟨1, by simp⟩ (mem_self _ _) ⟨1, by simp⟩
    ⟨_, hA, _, hB, ⟨1, by simp⟩, ⟨qi, by simp⟩, ⟨1, by simp⟩, ⟨qi, by simp⟩, hAB⟩ ho
    (1 - qj, qj) (1 - qj, qj * qi) ((1 - qj) * qi, qj * qi)
    ⟨qj, by simp [sub_eq_add_neg]⟩
    ⟨_, hN, mem_self _ _, ⟨1, by simp⟩, ⟨qj, by simp [sub_eq_add_neg]⟩⟩
    ⟨qj, by simp [sub_eq_add_neg, add_mul]⟩
    ⟨Ln (1 - qj, qj) (0, 1), mem_Lines (by simp), _, hB, mem_self _ _,
      ⟨qj * qi - qj, by simp⟩, ⟨1, by simp⟩, ⟨qi, by simp⟩, par_same _ _ _⟩
    ⟨Ln (1 - qj, qj * qi) (1, 0), mem_Lines (by simp), _, hA, mem_self _ _,
      ⟨(1 - qj) * qi - (1 - qj), by simp⟩, ⟨1, by simp⟩, ⟨qi, by simp⟩, par_same _ _ _⟩
  have hxo : ((1 - qj, qj) : ℍ[ℚ] × ℍ[ℚ]) ≠ (0, 0) := by
    intro h1
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only [] at h2 h3
    rw [h3] at h2
    simp at h2
  obtain ⟨c, hc⟩ := through hoC hxC hzC hxo
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  simp at h1 h2
  have h3 : c = qi := by
    have h4 : c = c * (1 - qj) + c * qj := by rw [← mul_add]; simp
    rw [h4, ← h1, ← h2, ← add_mul]; simp
  rw [h3] at h2
  exact not_comm h2.symm
