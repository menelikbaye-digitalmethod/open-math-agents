import OMAStatements.S_mo_168784

namespace OMA_Lattice168784

private def dot {n : ℕ} (q x : Fin n → ℤ) : ℤ := ∑ i, x i * q i

private lemma dot_cons {n : ℕ} (q : Fin (n + 1) → ℤ) (x : ℤ) (y : Fin n → ℤ) :
    dot q (Fin.cons x y) = x * q 0 + dot (fun i => q i.succ) y := by
  simp [dot, Fin.sum_univ_succ]

private lemma dot_split {n : ℕ} (q x : Fin (n + 1) → ℤ) :
    dot q x = x 0 * q 0 + dot (fun i => q i.succ) (fun i => x i.succ) := by
  simp [dot, Fin.sum_univ_succ]

private lemma dot_submul {n : ℕ} (q x y : Fin n → ℤ) (c : ℤ) :
    dot q (fun i => x i - c * y i) = dot q x - c * dot q y := by
  simp [dot, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

private def mass {n : ℕ} (x : Fin n → ℤ) : ℤ := ∑ i, |x i|

private lemma mass_cons {n : ℕ} (x : ℤ) (y : Fin n → ℤ) :
    mass (Fin.cons x y) = |x| + mass y := by
  simp [mass, Fin.sum_univ_succ]

private def gcdRow (a : ℕ) : (n : ℕ) → (Fin n → ℤ) → ℕ
  | 0, _ => a
  | n + 1, q => Int.gcd (gcdRow a n (fun i => q i.succ) : ℤ) (q 0)

private lemma gcdRow_pos {a : ℕ} (ha : 0 < a) :
    ∀ (n : ℕ) (q : Fin n → ℤ), 0 < gcdRow a n q := by
  intro n
  induction n with
  | zero => intro q; exact ha
  | succ n ih =>
    intro q
    exact Int.gcd_pos_iff.mpr (Or.inl (by exact_mod_cast (ih _).ne'))

private lemma affine_gcd (d b z : ℤ) :
    (∃ t : ℤ, d ∣ z + t * b) ↔ (Int.gcd d b : ℤ) ∣ z := by
  let g : ℤ := Int.gcd d b
  change (∃ t : ℤ, d ∣ z + t * b) ↔ g ∣ z
  have hgd : g ∣ d := Int.gcd_dvd_left d b
  have hgb : g ∣ b := Int.gcd_dvd_right d b
  constructor
  · rintro ⟨t, ht⟩
    rw [show z = (z + t * b) - t * b by ring]
    exact dvd_sub (hgd.trans ht) (dvd_mul_of_dvd_right hgb t)
  · rintro ⟨v, hv⟩
    refine ⟨-d.gcdB b * v, d.gcdA b * v, ?_⟩
    rw [hv, show g = d * d.gcdA b + b * d.gcdB b from Int.gcd_eq_gcd_ab d b]
    ring

private lemma affine_row (a : ℕ) :
    ∀ (n : ℕ) (q : Fin n → ℤ) (z : ℤ),
      (∃ y : Fin n → ℤ, (a : ℤ) ∣ z + dot q y) ↔ (gcdRow a n q : ℤ) ∣ z := by
  intro n
  induction n with
  | zero =>
    intro q z
    simp [gcdRow, dot]
  | succ n ih =>
    intro q z
    let q' : Fin n → ℤ := fun i => q i.succ
    change (∃ y : Fin (n + 1) → ℤ, (a : ℤ) ∣ z + dot q y) ↔
      (Int.gcd (gcdRow a n q' : ℤ) (q 0) : ℤ) ∣ z
    rw [← affine_gcd]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y 0, (ih q' _).mp ⟨fun i => y i.succ, ?_⟩⟩
      rw [dot_split] at hy
      rwa [← add_assoc] at hy
    · rintro ⟨t, ht⟩
      obtain ⟨y, hy⟩ := (ih q' _).mpr ht
      refine ⟨Fin.cons t y, ?_⟩
      rw [dot_cons, ← add_assoc]
      exact hy

private lemma gcd_step (d b k : ℤ) (hg : (Int.gcd d b : ℤ) ≠ 0)
    (hd : d = (Int.gcd d b : ℤ) * k) (x : ℤ) :
    d ∣ x * b ↔ k ∣ x := by
  let g : ℤ := Int.gcd d b
  change g ≠ 0 at hg
  change d = g * k at hd
  constructor
  · intro hx
    have hgx : d ∣ g * x := by
      have eqg : g = d * d.gcdA b + b * d.gcdB b := Int.gcd_eq_gcd_ab d b
      have h1 : d ∣ d * (d.gcdA b * x) := dvd_mul_right _ _
      have h2 : d ∣ (x * b) * d.gcdB b := dvd_mul_of_dvd_left hx _
      rw [show g * x = d * (d.gcdA b * x) + (x * b) * d.gcdB b by rw [eqg]; ring]
      exact dvd_add h1 h2
    rw [hd] at hgx
    exact Int.dvd_of_mul_dvd_mul_left hg hgx
  · rintro ⟨c, hc⟩
    obtain ⟨v, hv⟩ : g ∣ b := Int.gcd_dvd_right d b
    refine ⟨c * v, ?_⟩
    rw [hc, hd, hv]
    ring


private def combo {n : ℕ} {ι : Type} (b : Fin n → ι → ℤ)
    (c : Fin n → ℤ) (i : ι) : ℤ := ∑ j, c j * b j i

private lemma combo_cons {n : ℕ} {ι : Type} (u : ι → ℤ) (b : Fin n → ι → ℤ)
    (c : Fin (n + 1) → ℤ) (i : ι) :
    combo (Fin.cons u b) c i = c 0 * u i + combo b (fun j => c j.succ) i := by
  simp [combo, Fin.sum_univ_succ]

private lemma dot_combo {n m : ℕ} (q : Fin n → ℤ) (b : Fin m → Fin n → ℤ)
    (c : Fin m → ℤ) :
    dot q (combo b c) = ∑ j, c j * dot q (b j) := by
  simp only [dot, combo, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private lemma dot_add {n : ℕ} (q x y : Fin n → ℤ) :
    dot q (fun i => x i + y i) = dot q x + dot q y := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private lemma combo_congruent {n m : ℕ} (a : ℤ) (q : Fin n → ℤ)
    (b : Fin m → Fin n → ℤ) (hb : ∀ j, a ∣ dot q (b j)) (c : Fin m → ℤ) :
    a ∣ dot q (combo b c) := by
  rw [dot_combo]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hb j) _

private lemma extend_combo {n : ℕ} (k : ℤ) (u : Fin n → ℤ) (b : Fin n → Fin n → ℤ)
    (c : Fin (n + 1) → ℤ) :
    combo (Fin.cons (Fin.cons k u) (fun j => Fin.cons 0 (b j))) c =
      Fin.cons (c 0 * k) (fun i => c 0 * u i + combo b (fun j => c j.succ) i) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [combo_cons]
    simp [combo]
  · rw [combo_cons]
    simp [combo]

-- Each column has length at most one plus the residue budget.
private lemma short_congruence_basis {a : ℕ} (ha : 0 < a) :
    ∀ (n : ℕ) (q : Fin n → ℤ), ∃ (R : ℤ) (b : Fin n → Fin n → ℤ),
      0 ≤ R ∧ (gcdRow a n q : ℤ) * (R + 1) ≤ a ∧
      (∀ j, (a : ℤ) ∣ dot q (b j)) ∧ (∀ j, mass (b j) ≤ R + 1) ∧
      Function.Injective (combo b) ∧
      (∀ x, (a : ℤ) ∣ dot q x → ∃ c, combo b c = x) ∧
      (∀ x : Fin n → ℤ, ∃ (c r : Fin n → ℤ), (∀ i, x i = combo b c i + r i) ∧ mass r ≤ R) := by
  intro n
  induction n with
  | zero =>
    intro q
    refine ⟨0, Fin.elim0, le_rfl, ?_, (fun j => j.elim0), (fun j => j.elim0), ?_, ?_, ?_⟩
    · simp [gcdRow]
    · intro c d _
      funext j
      exact j.elim0
    · intro x _
      exact ⟨Fin.elim0, funext fun j => j.elim0⟩
    · intro x
      exact ⟨Fin.elim0, Fin.elim0, (fun i => i.elim0), by simp [mass]⟩
  | succ n ih =>
    intro q
    let q' : Fin n → ℤ := fun i => q i.succ
    let d : ℤ := gcdRow a n q'
    let g : ℤ := Int.gcd d (q 0)
    have hd0 : 0 < d := by
      change (0 : ℤ) < (gcdRow a n q' : ℤ)
      exact_mod_cast gcdRow_pos ha n q'
    have hg0 : 0 < g := by
      change (0 : ℤ) < (d.gcd (q 0) : ℤ)
      exact_mod_cast Int.gcd_pos_iff.mpr (Or.inl hd0.ne')
    obtain ⟨k, hdk⟩ : g ∣ d := Int.gcd_dvd_left d (q 0)
    have hk : 0 < k := pos_of_mul_pos_right (hdk ▸ hd0) hg0.le
    have hk1 : 1 ≤ k := by omega
    have hstep (x : ℤ) : d ∣ x * q 0 ↔ k ∣ x := gcd_step _ _ _ hg0.ne' hdk x
    obtain ⟨R, b, hR, hbudget, hb, hmass, hinj, hspan, hreduce⟩ := ih q'
    change d * (R + 1) ≤ (a : ℤ) at hbudget
    obtain ⟨u₀, hu₀⟩ := (affine_row a n q' (k * q 0)).mpr ((hstep k).mpr (dvd_refl k))
    obtain ⟨c₀, u, hred, hu⟩ := hreduce u₀
    have hred' : u₀ = fun i => combo b c₀ i + u i := funext hred
    have hu' : (a : ℤ) ∣ k * q 0 + dot q' u := by
      have h₀ := hu₀
      rw [hred', dot_add] at h₀
      have h₁ := combo_congruent (a : ℤ) q' b hb c₀
      rw [show k * q 0 + dot q' u = (k * q 0 + (dot q' (combo b c₀) + dot q' u)) -
        dot q' (combo b c₀) by ring]
      exact dvd_sub h₀ h₁
    let B : Fin (n + 1) → Fin (n + 1) → ℤ :=
      Fin.cons (Fin.cons k u) (fun j => Fin.cons 0 (b j))
    have hB (c : Fin (n + 1) → ℤ) := extend_combo k u b c
    refine ⟨R + k - 1, B, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change g * (R + k - 1 + 1) ≤ (a : ℤ)
      calc
        _ = g * (R + k) := by ring
        _ ≤ g * (k * (R + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hg0.le
          nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hR]
        _ = d * (R + 1) := by rw [hdk]; ring
        _ ≤ _ := hbudget
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [B, dot_cons] using hu'
      · simpa [B, dot_cons] using hb i
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · change mass (Fin.cons k u) ≤ R + k - 1 + 1
        rw [mass_cons, abs_of_pos hk]
        omega
      · change mass (Fin.cons 0 (b i)) ≤ R + k - 1 + 1
        rw [mass_cons, abs_zero, zero_add]
        have := hmass i
        omega
    · intro c c' h
      change combo B c = combo B c' at h
      unfold B at h
      rw [hB c, hB c'] at h
      have hh := congrFun h (0 : Fin (n + 1))
      simp only [Fin.cons_zero] at hh
      have hhead : c 0 = c' 0 := mul_right_cancel₀ hk.ne' hh
      have htail : (fun i : Fin n => c i.succ) = fun i => c' i.succ := by
        apply hinj
        funext i
        have ht := congrFun h i.succ
        simp only [Fin.cons_succ, hhead] at ht
        exact add_left_cancel ht
      funext i
      exact Fin.cases hhead (congrFun htail) i
    · intro x hx
      have hhead : k ∣ x 0 := (hstep _).mp ((affine_row a n q' _).mp
        ⟨fun i => x i.succ, by rwa [dot_split] at hx⟩)
      obtain ⟨t, ht⟩ := hhead
      let w : Fin n → ℤ := fun i => x i.succ - t * u i
      have hw : (a : ℤ) ∣ dot q' w := by
        have hv := hx
        rw [dot_split, ht] at hv
        unfold w
        rw [dot_submul, show dot (fun i : Fin n => q i.succ) (fun i => x i.succ) -
          t * dot q' u = k * t * q 0 + dot (fun i : Fin n => q i.succ) (fun i => x i.succ) -
            t * (k * q 0 + dot q' u) by ring]
        exact dvd_sub hv (dvd_mul_of_dvd_right hu' t)
      obtain ⟨c, hc⟩ := hspan w hw
      refine ⟨Fin.cons t c, ?_⟩
      unfold B
      rw [hB]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ht, mul_comm]
      · simp only [Fin.cons_zero, Fin.cons_succ]
        have hj := congrFun hc j
        change combo b c j = x j.succ - t * u j at hj
        rw [hj]
        ring
    · intro x
      let t := x 0 / k
      let w : Fin n → ℤ := fun i => x i.succ - t * u i
      obtain ⟨c, r, hcr, hr⟩ := hreduce w
      refine ⟨Fin.cons t c, Fin.cons (x 0 % k) r, ?_, ?_⟩
      · intro i
        unfold B
        rw [hB]
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          have heq := Int.emod_add_mul_ediv (x 0) k
          dsimp [t]
          linarith
        · simp only [Fin.cons_zero, Fin.cons_succ]
          have hj := hcr j
          change x j.succ - t * u j = combo b c j + r j at hj
          change x j.succ = t * u j + combo b c j + r j
          omega
      · rw [mass_cons, abs_of_nonneg (Int.emod_nonneg _ hk.ne')]
        have := Int.emod_lt_of_pos (x 0) hk
        omega


private lemma mass_sq_bound {n : ℕ} (x : Fin n → ℤ) :
    (∑ i, x i ^ 2) ≤ mass x ^ 2 := by
  unfold mass
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => |x i|) (fun i _ => abs_nonneg (x i))
  simpa only [sq_abs] using h

private lemma norm_split {n : ℕ} (x : Fin (n + 1) → ℤ) :
    (∑ i, x i ^ 2) = x 0 ^ 2 + ∑ i : Fin n, x i.succ ^ 2 := by
  rw [Fin.sum_univ_succ]

private lemma short_orthogonal_basis {n : ℕ} (p : Fin (n + 1) → ℤ) (hp : p 0 ≠ 0) :
    ∃ b : Fin n → Fin (n + 1) → ℤ,
      (∀ j, dot p (b j) = 0) ∧
      (∀ v, dot p v = 0 → ∃! c : Fin n → ℤ, v = combo b c) ∧
      ∀ j, (∑ i, b j i ^ 2) ≤ ∑ i, p i ^ 2 := by
  let a : ℕ := (p 0).natAbs
  let q : Fin n → ℤ := fun i => p i.succ
  have ha : 0 < a := Int.natAbs_pos.mpr hp
  obtain ⟨R, u, hR, hbudget, hu, hmass, hinj, hspan, _⟩ := short_congruence_basis ha n q
  have hg : (1 : ℤ) ≤ (gcdRow a n q : ℤ) := by
    have h := gcdRow_pos ha n q
    exact_mod_cast h
  have hR' : R + 1 ≤ (a : ℤ) := calc
    R + 1 = 1 * (R + 1) := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hg (by omega)
    _ ≤ _ := hbudget
  let lift (x : Fin n → ℤ) : Fin (n + 1) → ℤ :=
    Fin.cons (-(dot q x) / p 0) x
  let b : Fin n → Fin (n + 1) → ℤ := fun j => lift (u j)
  have htail (j : Fin n) (i : Fin n) : b j i.succ = u j i := by
    simp [b, lift]
  have hlift (j : Fin n) : dot p (b j) = 0 := by
    have hj : p 0 ∣ -(dot q (u j)) := dvd_neg.mpr (Int.natAbs_dvd.mp (hu j))
    simp [b, lift, q, dot_cons, Int.ediv_mul_cancel_of_dvd hj]
  have hcomb (c : Fin n → ℤ) : dot p (combo b c) = 0 := by
    simp [dot_combo, hlift]
  have hct (c : Fin n → ℤ) (i : Fin n) : combo b c i.succ = combo u c i := by
    simp only [combo, htail]
  refine ⟨b, hlift, ?_, ?_⟩
  · intro v hv
    let x : Fin n → ℤ := fun i => v i.succ
    have heq : v 0 * p 0 + dot q x = 0 := by simpa [dot_split, q, x] using hv
    have hdvd : (a : ℤ) ∣ dot q x := Int.natAbs_dvd.mpr
      ⟨-(v 0), by nlinarith⟩
    obtain ⟨c, hc⟩ := hspan x hdvd
    have ht (i : Fin n) : v i.succ = combo b c i.succ := by
      rw [hct, hc]
    have hdots : dot q x = dot q (fun i => combo b c i.succ) := by
      congr 1
      exact funext ht
    have heq' : combo b c 0 * p 0 + dot q (fun i => combo b c i.succ) = 0 := by
      simpa [dot_split, q] using hcomb c
    rw [← hdots] at heq'
    have h0 : v 0 = combo b c 0 :=
      mul_right_cancel₀ hp (by linarith)
    refine ⟨c, funext fun i => Fin.cases h0 ht i, ?_⟩
    intro c' hc'
    apply hinj
    funext i
    rw [hc, ← hct, ← hc']
  · intro j
    have hnorm : (∑ i, u j i ^ 2) ≤ p 0 ^ 2 := calc
      _ ≤ mass (u j) ^ 2 := mass_sq_bound _
      _ ≤ (a : ℤ) ^ 2 := by
        apply pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg (u j i))
        exact (hmass j).trans hR'
      _ = _ := by simp [a, sq_abs]
    have hcs : dot q (u j) ^ 2 ≤ (∑ i, u j i ^ 2) * ∑ i, q i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u j) q
    have h0 : b j 0 * p 0 + dot q (u j) = 0 := by
      simpa [dot_split, q, htail] using hlift j
    have hdot : dot q (u j) = -(b j 0 * p 0) := by linarith
    rw [hdot, neg_sq, mul_pow] at hcs
    have hnq : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (q i)
    have hhead : b j 0 ^ 2 ≤ ∑ i, q i ^ 2 := by
      have h := hcs.trans (mul_le_mul_of_nonneg_right hnorm hnq)
      apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hp)
      simpa only [mul_comm (p 0 ^ 2)] using h
    rw [norm_split (b j), norm_split p]
    simp only [htail]
    exact (add_le_add hhead hnorm).trans_eq (add_comm _ _)

private lemma dot_reindex {n : ℕ} (e : Equiv.Perm (Fin n)) (p v : Fin n → ℤ) :
    dot (p ∘ e) (v ∘ e) = dot p v := by
  exact Equiv.sum_comp e (fun i => v i * p i)

private lemma norm_reindex {n : ℕ} (e : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :
    (∑ i, (v ∘ e) i ^ 2) = ∑ i, v i ^ 2 :=
  Equiv.sum_comp e (fun i => v i ^ 2)

private lemma short_basis {n : ℕ} (p : Fin (n + 1) → ℤ)
    (hp : ∃ i, p i ≠ 0) :
    ∃ b : Fin n → Fin (n + 1) → ℤ,
      (∀ j, dot p (b j) = 0) ∧
      (∀ v, dot p v = 0 → ∃! c : Fin n → ℤ, v = combo b c) ∧
      ∀ j, (∑ i, b j i ^ 2) ≤ ∑ i, p i ^ 2 := by
  obtain ⟨i, hi⟩ := hp
  let e := Equiv.swap (0 : Fin (n + 1)) i
  have he : (p ∘ e) 0 ≠ 0 := by simpa [e] using hi
  obtain ⟨b, hb, hs, hn⟩ := short_orthogonal_basis (p ∘ e) he
  let B : Fin n → Fin (n + 1) → ℤ := fun j => b j ∘ e.symm
  have hp' : (p ∘ e) ∘ e.symm = p := by ext j; simp
  refine ⟨B, ?_, ?_, ?_⟩
  · intro j
    have h := dot_reindex e.symm (p ∘ e) (b j)
    rw [hp'] at h
    exact h.trans (hb j)
  · intro v hv
    have hv' := (dot_reindex e p v).trans hv
    obtain ⟨c, hc, huniq⟩ := hs (v ∘ e) hv'
    refine ⟨c, ?_, ?_⟩
    · funext j
      have hj := congrFun hc (e.symm j)
      simpa [B, combo] using hj
    · intro c' hc'
      apply huniq
      funext j
      have hj := congrFun hc' (e j)
      simpa [B, combo] using hj
  · intro j
    rw [show B j = b j ∘ e.symm from rfl, norm_reindex]
    exact (hn j).trans_eq (norm_reindex e p)

end OMA_Lattice168784

theorem OMA.solution : type_of% @OMA.S_mo_168784.main := by
  intro J p hp
  have hnonzero : ∃ i, p i ≠ 0 := by
    by_contra! hz
    exact not_isUnit_zero (hp 0 (fun i => by simp [hz i]))
  cases J with
  | zero => exact False.elim (let ⟨i, _⟩ := hnonzero; i.elim0)
  | succ n =>
    rw [Nat.succ_sub_one]
    obtain ⟨b, horth, hspan, hnorm⟩ := OMA_Lattice168784.short_basis p hnonzero
    have hcombo (c : Fin n → ℤ) :
        OMA_Lattice168784.combo b c = ∑ j, c j • b j := by
      funext i
      simp only [OMA_Lattice168784.combo, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      change c j * b j i = c j • b j i
      exact (zsmul_eq_mul _ _).symm
    refine ⟨b, horth, ?_, hnorm⟩
    intro v hv
    simpa only [hcombo] using hspan v hv
