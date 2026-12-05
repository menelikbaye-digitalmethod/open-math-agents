import OMAStatements.S_mo_33411

/-!
Fix the first coordinates of the tuple. Write B for their product and A for
the sum of their products with one coordinate omitted. Appending u and v gives
n = Auv + B(u+v), so (B+Au)(B+Av) = An+B². A divisor strictly below the
square root selects the smaller new coordinate. For a one-coordinate initial
tuple A = 1. Taking that coordinate to be 1 handles every n ≥ 16 except
when n+1 is a prime, twice a prime, or the square of a prime.
-/

namespace OMA.R_mo_33411_R1

/-- Ternary case for the three families left over after trying a = 1. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n > N, (∃ p : ℕ, p.Prime ∧ (n+1 = p ∨ n+1 = 2*p ∨ n+1 = p^2)) →
    ∃ a d : ℕ, 0 < a ∧ 2 * a < d ∧
    d * d < n + a ^ 2 ∧ d ∣ n + a ^ 2

/-- Higher arities. Find a small divisor in the residue class of the product
of the initial entries. Only in the noncoprime case must the complementary
divisor's residue be checked separately. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n > N, ∃ x : Fin k → ℕ,
    (∀ i, 0 < x i) ∧ StrictMono x ∧
    let A := ∑ i, ∏ j ∈ Finset.univ.erase i, x j
    let B := ∏ i, x i
    let T := A * n + B ^ 2
    ∃ d : ℕ, (∀ i, B + A * x i < d) ∧ d * d < T ∧ d ∣ T ∧
      B ≡ d [MOD A] ∧ (¬ A.Coprime B → B ≡ T / d [MOD A])

section

private lemma small_divisor {t : ℕ} (ht : 16 < t)
    (hex : ¬ ∃ p : ℕ, p.Prime ∧ (t = p ∨ t = 2*p ∨ t = p^2)) :
    ∃ d : ℕ, 2 < d ∧ d*d < t ∧ d ∣ t := by
  by_cases heven : 2 ∣ t
  · obtain ⟨s, rfl⟩ := heven
    by_cases hs : 2 ∣ s
    · obtain ⟨r, rfl⟩ := hs
      exact ⟨4, by decide, ht, r, by ring⟩
    · have hp := Nat.minFac_prime (n := s) (by omega)
      have hn : ¬ s.Prime := fun h ↦ hex ⟨s, h, Or.inr (Or.inl rfl)⟩
      have hd : s.minFac ≠ 2 := fun h ↦ hs (h ▸ Nat.minFac_dvd s)
      refine ⟨s.minFac, lt_of_le_of_ne hp.two_le hd.symm, ?_,
        (Nat.minFac_dvd s).trans (dvd_mul_left s 2)⟩
      have hsq := Nat.minFac_sq_le_self (n := s) (by omega) hn
      rw [pow_two] at hsq
      omega
  · have hp := Nat.minFac_prime (n := t) (by omega)
    have hd : t.minFac ≠ 2 := fun h ↦ heven (h ▸ Nat.minFac_dvd t)
    have hn : ¬ t.Prime := fun h ↦ hex ⟨t, h, Or.inl rfl⟩
    have hsq := Nat.minFac_sq_le_self (n := t) (by omega) hn
    have hne : t ≠ t.minFac^2 := fun h ↦ hex ⟨t.minFac, hp, Or.inr (Or.inr h)⟩
    exact ⟨t.minFac, lt_of_le_of_ne hp.two_le hd.symm,
      by simpa [pow_two] using lt_of_le_of_ne hsq hne.symm, Nat.minFac_dvd t⟩

private lemma append_sum {k : ℕ} (x : Fin k → ℕ) (y : ℕ)
    (hx : ∀ i, 0 < x i) (hy : 0 < y) :
    (∑ i, ∏ j ∈ Finset.univ.erase i, (Fin.snoc x y : Fin (k+1) → ℕ) j) =
      (∑ i, ∏ j ∈ Finset.univ.erase i, x j) * y + ∏ j, x j := by
  let z : Fin (k+1) → ℕ := Fin.snoc x y
  have total : (∏ j, z j) = (∏ j, x j) * y := Fin.prod_snoc y x
  have omitted (i : Fin (k+1)) := Finset.prod_erase_mul Finset.univ z (Finset.mem_univ i)
  have last : (∏ j ∈ Finset.univ.erase (Fin.last k), z j) = ∏ j, x j := by
    apply Nat.eq_of_mul_eq_mul_right hy
    simpa [z, total] using (omitted (Fin.last k))
  have init (i : Fin k) :
      (∏ j ∈ Finset.univ.erase i.castSucc, z j) =
        (∏ j ∈ Finset.univ.erase i, x j) * y := by
    apply Nat.eq_of_mul_eq_mul_right (hx i)
    calc
      _ = ∏ j, z j := by simpa [z] using omitted i.castSucc
      _ = _ := by rw [total, mul_right_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  change (∑ i, ∏ j ∈ Finset.univ.erase i, z j) = _
  rw [Fin.sum_univ_castSucc, last, Finset.sum_mul]
  simp_rw [init]

private lemma snoc_mono {k : ℕ} {x : Fin k → ℕ} {y : ℕ}
    (hx : StrictMono x) (hy : ∀ i, x i < y) : StrictMono (Fin.snoc x y : Fin (k+1) → ℕ) := by
  intro i j hij
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp_all [Fin.snoc_last, Fin.snoc_castSucc]
  · exact False.elim ((not_lt_of_ge (Fin.le_last _)) hij)
  · exact hx hij

private lemma snoc_pos {k : ℕ} {x : Fin k → ℕ} {y : ℕ}
    (hx : ∀ i, 0 < x i) (hy : 0 < y) : ∀ i, 0 < (Fin.snoc x y : Fin (k+1) → ℕ) i := by
  intro i
  cases i using Fin.lastCases <;> simp [hx, hy]

private lemma extend_pair {k n u v : ℕ} (x : Fin k → ℕ) (hx : ∀ i, 0 < x i)
    (hmono : StrictMono x) (hu : 0 < u) (hxu : ∀ i, x i < u) (huv : u < v)
    (hn : n = (∑ i, ∏ j ∈ Finset.univ.erase i, x j) * u * v + (∏ j, x j) * (u + v)) :
    ∃ z : Fin (k+2) → ℕ, (∀ i, 0 < z i) ∧ StrictMono z ∧
      n = ∑ i, ∏ j ∈ Finset.univ.erase i, z j := by
  let w : Fin (k+1) → ℕ := Fin.snoc x u
  have hw : ∀ i, 0 < w i := snoc_pos hx hu
  have hwv : ∀ i, w i < v := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa [w] using huv
    | cast i => simpa [w] using (hxu i).trans huv
  refine ⟨Fin.snoc w v, snoc_pos hw (hu.trans huv), snoc_mono (snoc_mono hmono hxu) hwv, ?_⟩
  rw [append_sum w v hw (hu.trans huv), show w = Fin.snoc x u from rfl,
    append_sum x u hx hu, Fin.prod_snoc, hn]
  ring

private lemma recover {A B n d : ℕ} (hA : 0 < A) (hd : B < d)
    (hs : d * d < A*n + B^2) (hdiv : d ∣ A*n + B^2)
    (hr : B ≡ d [MOD A]) (he : ¬ A.Coprime B → B ≡ (A*n + B^2) / d [MOD A]) :
    ∃ u v : ℕ, d = B + A*u ∧ u < v ∧ n = A*u*v + B*(u+v) := by
  let T := A*n + B^2
  let e := T / d
  have hde : d * e = T := Nat.mul_div_cancel' hdiv
  have hlt : d < e := by
    apply Nat.lt_of_mul_lt_mul_left
    exact hs.trans_eq hde.symm
  have her : B ≡ e [MOD A] := by
    by_cases hc : A.Coprime B
    · apply Nat.ModEq.cancel_left_of_coprime hc
      calc
        B * B ≡ T [MOD A] := by simp [T, Nat.ModEq, pow_two]
        _ = d * e := hde.symm
        _ ≡ B * e [MOD A] := hr.symm.mul_right e
    · exact he hc
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add hd.le).mp hr
  obtain ⟨v, hv⟩ := (Nat.modEq_iff_exists_eq_add (hd.trans hlt).le).mp her
  refine ⟨u, v, hu, ?_, ?_⟩
  · rw [hu, hv] at hlt
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hlt)
  · have eqn : (B + A*u)*(B + A*v) = A*n + B^2 := by
      simpa only [← hu, ← hv] using hde
    apply Nat.eq_of_mul_eq_mul_left hA
    nlinarith only [eqn]

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_33411.main := by
  intro h1 h2 m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m-2, by omega⟩
  match k with
  | 0 =>
    refine ⟨2, fun n hn ↦ ?_⟩
    apply extend_pair (u := 1) (v := n-1) (Fin.elim0 : Fin 0 → ℕ)
      (fun i ↦ i.elim0) (fun i ↦ i.elim0) (by decide) (fun i ↦ i.elim0) (by omega)
    simp
    omega
  | 1 =>
    obtain ⟨N, hN⟩ := h1
    refine ⟨max N 15, fun n hn ↦ ?_⟩
    obtain ⟨a, d, ha, had, hs, hdiv⟩ : ∃ a d : ℕ, 0 < a ∧ 2*a < d ∧
        d*d < n+a^2 ∧ d ∣ n+a^2 := by
      by_cases hex : ∃ p : ℕ, p.Prime ∧ (n+1 = p ∨ n+1 = 2*p ∨ n+1 = p^2)
      · exact hN n (lt_of_le_of_lt (le_max_left ..) hn) hex
      · obtain ⟨d, hd, hs, hdiv⟩ := small_divisor (t := n+1) (by omega) hex
        exact ⟨1, d, by decide, by simpa using hd, by simpa using hs, by simpa using hdiv⟩
    obtain ⟨u, v, hu, huv, heq⟩ := recover (A := 1) (B := a) (n := n) (d := d)
      (by decide) (by omega) (by simpa using hs) (by simpa using hdiv)
      (by simp [Nat.ModEq, Nat.mod_one]) (by simp)
    have hau : a < u := by omega
    apply extend_pair (fun _ : Fin 1 ↦ a) (fun _ ↦ ha) (fun _ _ h ↦ by omega)
      (ha.trans hau) (fun _ ↦ hau) huv
    simpa using heq
  | k+2 =>
    obtain ⟨N, hN⟩ := h2 (k+2) (by omega)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨x, hx, hm', d, hbound, hs, hdiv, hr, hcomp⟩ := hN n hn
    let A := ∑ i, ∏ j ∈ Finset.univ.erase i, x j
    let B := ∏ i, x i
    have hA : 0 < A := Finset.sum_pos (fun i _ ↦ Finset.prod_pos (fun j _ ↦ hx j))
      Finset.univ_nonempty
    have hd : B < d := lt_of_le_of_lt (Nat.le_add_right B (A * x 0)) (hbound 0)
    obtain ⟨u, v, hu, huv, heq⟩ := recover hA hd hs hdiv hr hcomp
    have hxu (i) : x i < u := by
      have hi : B + A * x i < B + A * u := hu ▸ hbound i
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left hi)
    exact extend_pair x hx hm' ((hx 0).trans (hxu 0)) hxu huv heq

end OMA.R_mo_33411_R1
