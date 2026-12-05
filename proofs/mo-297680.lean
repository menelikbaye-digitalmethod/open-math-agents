import OMAStatements.S_mo_297680
import Mathlib
namespace OMA.P297680
open Polynomial OMA.S_mo_297680

instance dirSys (A₀ : Type) [CommRing A₀] (f : A₀ →+* A₀) :
    DirectedSystem (fun _ : ℕ => A₀) (fun i j (_ : i ≤ j) => ⇑(f ^ (j - i))) where
  map_self := by intro i x; simp
  map_map := by
    intro k j i hij hjk x
    simp only [RingHom.coe_pow]
    rw [← Function.iterate_add_apply]
    congr 1
    omega

noncomputable def F : ℤ[X] →+* ℤ[X] := (expand ℤ 2).toRingHom

lemma F_apply (p : ℤ[X]) : F p = expand ℤ 2 p := rfl

lemma Fpow_eval (k : ℕ) (p : ℤ[X]) : ((F ^ k) p).eval 0 = p.eval 0 := by
  induction k generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    show ((F ^ n) (F p)).eval 0 = _
    rw [ih, F_apply, expand_eval]
    simp

lemma Fpow_inj (k : ℕ) : Function.Injective ⇑(F ^ k) := by
  rw [RingHom.coe_pow]
  apply Function.Injective.iterate
  exact expand_injective (by norm_num)

noncomputable abbrev ofn (n : ℕ) : ℤ[X] →+* Lim ℤ[X] F :=
  Ring.DirectLimit.of (fun _ : ℕ => ℤ[X]) (trans ℤ[X] F) n

lemma ofn_f (i j : ℕ) (h : i ≤ j) (x : ℤ[X]) : ofn j ((F ^ (j - i)) x) = ofn i x :=
  Ring.DirectLimit.of_f (G := fun _ : ℕ => ℤ[X]) (f := trans ℤ[X] F) h x

lemma ofn_inj (n : ℕ) : Function.Injective (ofn n) :=
  Ring.DirectLimit.of_injective (G := fun _ : ℕ => ℤ[X]) (fun i j _ => F ^ (j - i))
    (fun i j _ => Fpow_inj (j - i)) n

noncomputable def eps : Lim ℤ[X] F →+* ℤ :=
  Ring.DirectLimit.lift (fun _ : ℕ => ℤ[X]) (trans ℤ[X] F) ℤ (fun _ => evalRingHom 0)
    (fun i j _ x => by
      simp only [coe_evalRingHom]
      exact Fpow_eval (j - i) x)

lemma eps_ofn (n : ℕ) (x : ℤ[X]) : eps (ofn n x) = x.eval 0 := by
  simp [eps, ofn]

lemma disproof : ¬ (type_of% @OMA.S_mo_297680.main) := by
  intro h
  obtain ⟨I₀, hI⟩ := h ℤ[X] F (Ideal.span {ofn 1 X})
  set S := ⋃ n : ℕ, Ring.DirectLimit.of _ (trans ℤ[X] F) n '' (⇑(F ^ n) '' (I₀ : Set ℤ[X]))
    with hS
  have hsub : S ⊆ (Ideal.span {ofn 0 X} : Set (Lim ℤ[X] F)) := by
    intro z hz
    have hzI : z ∈ Ideal.span {ofn 1 X} := by rw [hI]; exact Ideal.subset_span hz
    rw [hS, Set.mem_iUnion] at hz
    obtain ⟨n, w, ⟨y, hy, rfl⟩, rfl⟩ := hz
    have e1 : Ring.DirectLimit.of _ (trans ℤ[X] F) n ((F ^ n) y) = ofn 0 y := by
      have := ofn_f 0 n (Nat.zero_le n) y
      simpa using this
    rw [e1] at hzI ⊢
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hzI
    have h0 : y.eval 0 = 0 := by
      have := congrArg eps hb
      rw [map_mul, eps_ofn, eps_ofn] at this
      simpa using this.symm
    have hdvd : X ∣ y := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact h0
    obtain ⟨q, rfl⟩ := hdvd
    rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    exact ⟨ofn 0 q, by rw [map_mul, mul_comm]⟩
  have hle : Ideal.span {ofn 1 X} ≤ Ideal.span {ofn 0 X} := by
    rw [hI, Ideal.span_le]; exact hsub
  have hmem : ofn 1 X ∈ Ideal.span {ofn 0 X} := hle (Ideal.subset_span rfl)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨m, q, rfl⟩ := Ring.DirectLimit.exists_of b
  set N := m + 1
  have e1 : ofn 1 X = ofn N ((F ^ (N - 1)) X) := (ofn_f 1 N (by omega) X).symm
  have e0 : ofn 0 X = ofn N ((F ^ (N - 0)) X) := (ofn_f 0 N (by omega) X).symm
  have eb : Ring.DirectLimit.of _ (trans ℤ[X] F) m q = ofn N ((F ^ (N - m)) q) :=
    (ofn_f m N (by omega) q).symm
  have e0' : ofn 0 X = ofn 1 X * ofn 1 X := by
    rw [← ofn_f 0 1 (by omega) X, ← map_mul]
    congr 1
    simp [F_apply, pow_two]
  rw [e0', eb, e1, ← map_mul, ← map_mul] at hb
  have hb' := ofn_inj N hb
  set P := (F ^ (N - 1)) X
  set Q := (F ^ (N - m)) q
  have hP0 : P.eval 0 = 0 := by
    have := Fpow_eval (N - 1) X
    rw [this]; simp
  have hPne : P ≠ 0 := by
    intro hP
    have : (F ^ (N - 1)) X = (F ^ (N - 1)) 0 := by rw [map_zero]; exact hP
    exact X_ne_zero (Fpow_inj _ this)
  have h1 : P * (Q * P - 1) = 0 := by
    have : Q * (P * P) - P = 0 := by rw [hb']; ring
    linear_combination this
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hPne h2
  · have := congrArg (eval 0) h2
    simp [hP0] at this

end OMA.P297680

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297680.main) := OMA.P297680.disproof
