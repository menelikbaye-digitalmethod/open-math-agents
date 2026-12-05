import OMAStatements.S_mo_379975
import Mathlib

open MvPolynomial

theorem OMA.mo379975_evd_pow {σ F A : Type*} [Field F] [Field A] [Algebra F A] [DecidableEq σ]
    (x : σ → A) (j k : σ) (m : ℕ) :
    eval₂ (algebraMap F A) x (pderiv j (X (R := F) k ^ m)) =
      if k = j then (m : A) * x k ^ (m - 1) else 0 := by
  rw [Derivation.leibniz_pow, pderiv_X]
  split_ifs with h
  · subst h; simp
  · simp [h]

theorem OMA.mo379975_evd_mul {σ F A : Type*} [Field F] [Field A] [Algebra F A] [DecidableEq σ]
    (x : σ → A) (j k l : σ) (m : ℕ) :
    eval₂ (algebraMap F A) x (pderiv j (X (R := F) k ^ m * X l)) =
      x k ^ m * (if l = j then 1 else 0) +
        x l * (if k = j then (m : A) * x k ^ (m - 1) else 0) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_mul,
    OMA.mo379975_evd_pow, pderiv_X]
  by_cases h1 : l = j
  · subst h1; simp
  · simp [Pi.single_apply, h1]

theorem OMA.solution : type_of% @OMA.S_mo_379975.main := by
  intro F _ p _ _ d n hd hn P
  have hcast : ∀ m : ℕ, ((m : AlgebraicClosure F) = 0 ↔ p ∣ m) := by
    intro m
    rw [← map_natCast (algebraMap F (AlgebraicClosure F)),
      map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective]
    exact CharP.cast_eq_zero_iff F p m
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨?_, ?_, ?_⟩
  · -- P ≠ 0
    intro h0
    by_cases hpd : p ∣ d
    · have hd2 : 2 ≤ d := le_trans hp2 (Nat.le_of_dvd hd hpd)
      have := congrArg (MvPolynomial.eval (Pi.single (Fin.last n) (1 : F))) h0
      simp only [P, if_pos hpd] at this
      have hz : ∀ i : Fin n, (Pi.single (Fin.last n) (1 : F) : Fin (n + 1) → F) i.castSucc = 0 :=
        fun i => Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne _
      simp [hz, zero_pow (show d - 1 ≠ 0 by omega)] at this
    · have := congrArg (MvPolynomial.eval (Pi.single (0 : Fin (n + 1)) (1 : F))) h0
      simp only [P, if_neg hpd] at this
      simp [Pi.single_apply, zero_pow (show d ≠ 0 by omega)] at this
  · -- homogeneous
    simp only [P]
    split_ifs with hpd
    · refine (isHomogeneous_X_pow _ _).add (IsHomogeneous.sum _ _ _ fun i _ => ?_)
      have := (isHomogeneous_X_pow (R := F) i.castSucc (d - 1)).mul (isHomogeneous_X (R := F) i.succ)
      rwa [Nat.sub_add_cancel hd] at this
    · exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow _ _
  · intro x hx hPx
    by_contra hall
    push_neg at hall
    apply hx
    by_cases hpd : p ∣ d
    · have hd0 : (d : AlgebraicClosure F) = 0 := (hcast d).2 hpd
      have hd2 : 2 ≤ d := le_trans hp2 (Nat.le_of_dvd hd hpd)
      have key : ∀ j, eval₂ (algebraMap F (AlgebraicClosure F)) x (pderiv j P) =
          ∑ i : Fin n, (x i.castSucc ^ (d - 1) * (if i.succ = j then 1 else 0) +
            x i.succ * (if i.castSucc = j then ((d - 1 : ℕ) : AlgebraicClosure F) *
              x i.castSucc ^ (d - 1 - 1) else 0)) := by
        intro j
        simp only [P, if_pos hpd, map_add, map_sum, eval₂_add, eval₂_sum,
          OMA.mo379975_evd_pow, OMA.mo379975_evd_mul, hd0, zero_mul, ite_self, zero_add]
      have hPx' : x (Fin.last n) ^ d + ∑ i : Fin n, x i.castSucc ^ (d - 1) * x i.succ = 0 := by
        simpa [P, if_pos hpd] using hPx
      have first : ∀ k : Fin n, ∑ i : Fin n, x i.castSucc ^ (d - 1) *
          (if i.succ = k.succ then (1 : AlgebraicClosure F) else 0) = x k.castSucc ^ (d - 1) := by
        intro k
        simp [Fin.succ_inj]
      rcases Nat.lt_or_ge 2 d with hd3 | hd3
      · -- d ≥ 3
        have step : ∀ k : Fin n, (k.val + 1 = n ∨ x k.succ = 0) → x k.castSucc = 0 := by
          intro k hk
          have h := hall k.succ
          rw [key, Finset.sum_add_distrib, first] at h
          have h2 : ∑ i : Fin n, x i.succ * (if i.castSucc = k.succ then
              ((d - 1 : ℕ) : AlgebraicClosure F) * x i.castSucc ^ (d - 1 - 1) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            split_ifs with hik
            · rcases hk with hk | hk
              · exfalso
                have := congrArg Fin.val hik
                simp at this
                have := i.isLt
                omega
              · rw [hik, hk, zero_pow (by omega : d - 1 - 1 ≠ 0)]; ring
            · simp
          rw [h2, add_zero] at h
          exact pow_eq_zero_iff (by omega) |>.1 h
        have allz : ∀ k : Fin n, x k.castSucc = 0 := by
          have : ∀ m : ℕ, ∀ k : Fin n, n - k.val ≤ m → x k.castSucc = 0 := by
            intro m
            induction m with
            | zero => intro k hk; have := k.isLt; omega
            | succ m ih =>
              intro k hk
              apply step
              by_cases hkn : k.val + 1 = n
              · exact Or.inl hkn
              · right
                have hlt : k.val + 1 < n := by have := k.isLt; omega
                have h1 := ih ⟨k.val + 1, hlt⟩ (by simp; omega)
                have e : (⟨k.val + 1, hlt⟩ : Fin n).castSucc = k.succ := by ext; simp
                rw [← e]; exact h1
          exact fun k => this n k (by omega)
        have hlast : x (Fin.last n) = 0 := by
          have hs : ∑ i : Fin n, x i.castSucc ^ (d - 1) * x i.succ = 0 :=
            Finset.sum_eq_zero (fun i _ => by rw [allz i, zero_pow (by omega)]; ring)
          rw [hs, add_zero] at hPx'
          exact pow_eq_zero_iff (by omega) |>.1 hPx'
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · exact hlast
        · exact allz k
      · -- d = 2
        have hd2' : d = 2 := by omega
        subst hd2'
        let y : ℕ → AlgebraicClosure F := fun m => if h : m < n + 1 then x ⟨m, h⟩ else 0
        have hy : ∀ (m : ℕ) (h : m < n + 1), y m = x ⟨m, h⟩ := fun m h => dif_pos h
        have hyc : ∀ k : Fin n, x k.castSucc = y k.val := by
          intro k; rw [hy k.val (by have := k.isLt; omega)]; rfl
        have hys : ∀ k : Fin n, x k.succ = y (k.val + 1) := by
          intro k; rw [hy (k.val + 1) (by have := k.isLt; omega)]; rfl
        have hyl : x (Fin.last n) = y n := by rw [hy n (by omega)]; rfl
        -- relations
        have E0 : y 1 = 0 := by
          have h := hall (Fin.castSucc (⟨0, hn⟩ : Fin n))
          rw [key, Finset.sum_add_distrib] at h
          have h1 : ∑ i : Fin n, x i.castSucc ^ (2 - 1) *
              (if i.succ = (Fin.castSucc (⟨0, hn⟩ : Fin n)) then (1 : AlgebraicClosure F) else 0)
              = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            rw [if_neg]; · simp
            intro h; have := congrArg Fin.val h; simp at this
          rw [h1, zero_add, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)] at h
          · simp only [hys] at h
            simpa using h
          · intro b _ hb
            rw [if_neg]; · simp
            intro h; exact hb (Fin.castSucc_injective _ h)
          · simp
        have Elt : ∀ k : ℕ, k + 1 < n → y k + y (k + 1 + 1) = 0 := by
          intro k hk
          have h := hall (Fin.succ (⟨k, by omega⟩ : Fin n))
          rw [key, Finset.sum_add_distrib, first] at h
          rw [Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin n)] at h
          · have e : (Fin.castSucc (⟨k + 1, hk⟩ : Fin n)) = Fin.succ (⟨k, by omega⟩ : Fin n) := by
              ext; simp
            rw [if_pos e] at h
            simp only [hyc, hys] at h
            simpa using h
          · intro b _ hb
            rw [if_neg]; · simp
            intro h; apply hb; ext; have := congrArg Fin.val h; simp at this; simp; omega
          · simp
        have Elast : y (n - 1) = 0 := by
          have h := hall (Fin.succ (⟨n - 1, by omega⟩ : Fin n))
          rw [key, Finset.sum_add_distrib, first] at h
          have h2 : ∑ i : Fin n, x i.succ * (if i.castSucc = Fin.succ (⟨n - 1, by omega⟩ : Fin n)
              then ((2 - 1 : ℕ) : AlgebraicClosure F) * x i.castSucc ^ (2 - 1 - 1) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            rw [if_neg]; · simp
            intro h; have := congrArg Fin.val h; simp at this; have := i.isLt; omega
          rw [h2, add_zero] at h
          simp only [hyc] at h
          simpa using h
        have ht : ∀ k : ℕ, k < n → y k * y (k + 1) = 0 := by
          intro k
          induction k with
          | zero => intro _; rw [E0, mul_zero]
          | succ k ih =>
            intro hk
            have h1 := Elt k (by omega)
            have h2 : y (k + 1 + 1) = - y k := by linear_combination h1
            rw [h2]
            linear_combination (-1 : AlgebraicClosure F) * ih (by omega)
        have hn0 : y n = 0 := by
          have hs : ∑ i : Fin n, x i.castSucc ^ (2 - 1) * x i.succ = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            rw [hyc, hys, pow_one]
            exact ht i.val i.isLt
          rw [hs, add_zero, hyl] at hPx'
          exact pow_eq_zero_iff (by norm_num) |>.1 hPx'
        have down : ∀ m : ℕ, ∀ k : ℕ, k ≤ n → n - k ≤ m → y k = 0 := by
          intro m
          induction m with
          | zero => intro k hk h; have : k = n := by omega
                    rw [this]; exact hn0
          | succ m ih =>
            intro k hk h
            by_cases hm : n - k ≤ m
            · exact ih k hk hm
            · by_cases hkn : k + 1 = n
              · have : k = n - 1 := by omega
                rw [this]; exact Elast
              · have h1 := Elt k (by omega)
                have h2 := ih (k + 1 + 1) (by omega) (by omega)
                rw [h2, add_zero] at h1
                exact h1
        funext j
        rw [show x j = y j.val by rw [hy j.val j.isLt]]
        exact down n j.val (by omega) (by omega)
    · have hd0 : (d : AlgebraicClosure F) ≠ 0 := fun h => hpd ((hcast d).1 h)
      have key : ∀ j, eval₂ (algebraMap F (AlgebraicClosure F)) x (pderiv j P) =
          (d : AlgebraicClosure F) * x j ^ (d - 1) := by
        intro j
        simp only [P, if_neg hpd, map_sum, eval₂_sum, OMA.mo379975_evd_pow]
        simp
      funext j
      have h := hall j
      rw [key] at h
      exact pow_eq_zero_iff (by
        intro h0; rw [h0, pow_zero, mul_one] at h; exact hd0 h) |>.1
        ((mul_eq_zero.1 h).resolve_left hd0)
