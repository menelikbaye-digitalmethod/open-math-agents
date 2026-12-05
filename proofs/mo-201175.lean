import OMAStatements.S_mo_201175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201175.main := by
  let step (n : ℕ) : ℕ := 3 * (n / 2)

  let iter (n k : ℕ) : ℕ := (step^[k]) n

  have residue (x y n : ℕ) (h : ∀ k, k < n → iter x k % 2 = iter y k % 2) :
      x ≡ y [MOD 2 ^ n] := by
    induction n generalizing x y with
    | zero => simp only [pow_zero, Nat.ModEq, Nat.mod_one]
    | succ n ih =>
      have h0 := h 0 (by omega)
      have hs : ∀ k, k < n → iter (step x) k % 2 = iter (step y) k % 2 := by
        intro k hk
        have t := h (k + 1) (by omega)
        simpa [iter, Function.iterate_succ_apply] using t
      have hx := ih (step x) (step y) hs
      have hc : Nat.Coprime (2 ^ n) 3 := (by decide : Nat.Coprime 2 3).pow_left n
      have hd : x / 2 ≡ y / 2 [MOD 2 ^ n] := by
        apply Nat.ModEq.cancel_left_of_coprime hc
        simpa [step] using hx
      have he := hd.mul_left' 2
      have hf := he.add (show x % 2 ≡ y % 2 [MOD 2 * 2 ^ n] by
        have h0' : x % 2 = y % 2 := by simpa [iter] using h0
        rw [h0'])
      have hx' : x = 2 * (x / 2) + x % 2 := by omega
      have hy' : y = 2 * (y / 2) + y % 2 := by omega
      simpa [pow_succ, Nat.mul_comm, ← hx', ← hy'] using hf

  have unique_itinerary (x y : ℕ) (h : ∀ k, iter x k % 2 = iter y k % 2) : x = y := by
    have hm := residue x y (x + y + 1) (by intros; exact h _)
    have hx : x < 2 ^ (x + y + 1) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self : x+y+1 < 2 ^ (x+y+1))
    have hy : y < 2 ^ (x + y + 1) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self : x+y+1 < 2 ^ (x+y+1))
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hm

  have grows (n : ℕ) (h : 6 ≤ n) : n < step n := by
    unfold step
    omega

  have iter_grows (x n : ℕ) (h : 6 ≤ x) : 6 ≤ iter x n := by
    induction n with
    | zero => simpa [iter] using h
    | succ n ih =>
      have := grows _ ih
      simpa [iter, Function.iterate_succ_apply'] using (show 6 ≤ step (iter x n) by omega)

  have iter_strict (x n : ℕ) (h : 6 ≤ x) (hn : 0 < n) : x < iter x n := by
    induction n with
    | zero => omega
    | succ n ih =>
      have t := grows (iter x n) (iter_grows x n h)
      rw [show iter x (n+1) = step (iter x n) by simp [iter, Function.iterate_succ_apply']]
      by_cases hn : n = 0
      · subst n; simpa [iter] using t
      · exact lt_trans (ih (by omega)) t

  have iter_add (x m n : ℕ) : iter x (m+n) = iter (iter x m) n := by
    simp only [iter]
    rw [Nat.add_comm m n, Function.iterate_add_apply]

  have not_periodic : ¬ ∃ N T : ℕ, 0 < T ∧ ∀ k, N ≤ k → iter 6 (k + T) % 2 = iter 6 k % 2 := by
    rintro ⟨N, T, ht, hp⟩
    have same : ∀ k, iter (iter 6 (N+T)) k % 2 = iter (iter 6 N) k % 2 := by
      intro k
      have := hp (N+k) (by omega)
      rw [← iter_add, ← iter_add]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    have eq := unique_itinerary _ _ same
    have grow := iter_strict (iter 6 N) T (iter_grows 6 N (by omega)) ht
    have : iter (iter 6 N) T = iter 6 (N+T) := by rw [iter_add]
    rw [this, eq] at grow
    omega


  let H : AddSubgroup ℤ := {
    carrier := {z | (2 : ℤ) ∣ z}
    zero_mem' := dvd_zero _
    add_mem' := by intro a b ha hb; exact dvd_add ha hb
    neg_mem' := by intro a ha; exact dvd_neg.mpr ha }

  have memH (x : ℤ) : x ∈ H ↔ (2 : ℤ) ∣ x := Iff.rfl

  let phi : H →+ ℤ := {
    toFun h := 3 * ((h : ℤ) / 2)
    map_zero' := by simp
    map_add' := by
      intro a b
      change 3 * (((a : ℤ) + b) / 2) = 3 * ((a : ℤ) / 2) + 3 * ((b : ℤ) / 2)
      rw [Int.add_ediv_of_dvd_left ((memH _).mp a.property)]
      ring }

  let rep (i : Fin 2) : ℤ := i.val

  let stepZ (z : ℤ) : ℤ := 3 * (z / 2)

  let parity (k : ℕ) : Fin 2 := ⟨iter 6 k % 2, Nat.mod_lt _ (by omega)⟩

  have transversal : ∀ z : ℤ, ∃! i : Fin 2, ∃ h : H, z = (h : ℤ) + rep i := by
    intro z
    refine ⟨⟨(z % 2).toNat, ?_⟩, ?_, ?_⟩
    · have h := Int.emod_nonneg z (by omega : (2 : ℤ) ≠ 0)
      have h' := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < 2)
      omega
    · refine ⟨⟨z - z % 2, ?_⟩, ?_⟩
      · apply (memH _).mpr
        change (2 : ℤ) ∣ z - z % 2
        refine ⟨z / 2, ?_⟩
        omega
      · simp only [rep, Int.toNat_of_nonneg (Int.emod_nonneg z (by norm_num : (2 : ℤ) ≠ 0))]
        omega
    · intro i hi
      obtain ⟨h, hh⟩ := hi
      apply Fin.ext
      simp only [rep] at hh
      have he : (2 : ℤ) ∣ (h : ℤ) := (memH _).mp h.property
      have hib := i.isLt
      have him : (i.val : ℤ) < 2 := by exact_mod_cast hib
      apply Int.ofNat_inj.mp
      simp only [Int.toNat_of_nonneg (Int.emod_nonneg z (by norm_num : (2 : ℤ) ≠ 0))]
      omega

  have step_spec (h : H) (i : Fin 2) : stepZ ((h : ℤ) + rep i) = phi h := by
    change 3 * (((h : ℤ) + (i.val : ℤ)) / 2) = 3 * ((h : ℤ) / 2)
    rw [Int.add_ediv_of_dvd_left ((memH _).mp h.property)]
    have hib := i.isLt
    have him : (i.val : ℤ) < 2 := by exact_mod_cast hib
    have hnon : 0 ≤ (i.val : ℤ) := by positivity
    have : (i.val : ℤ) / 2 = 0 := Int.ediv_eq_zero_of_lt hnon him
    simp [this]

  have iter_cast (x n : ℕ) : (stepZ^[n]) (x : ℤ) = (iter x n : ℤ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [iter, Function.iterate_succ_apply', stepZ, step, Int.natCast_ediv]

  have itinerary (k : ℕ) : ∃ h : H, (stepZ^[k]) (6 : ℤ) = (h : ℤ) + rep (parity k) := by
    have hh : (stepZ^[k]) (6 : ℤ) = (iter 6 k : ℤ) := by exact iter_cast 6 k
    rw [hh]
    refine ⟨⟨(iter 6 k : ℤ) - (iter 6 k % 2 : ℕ), ?_⟩, ?_⟩
    · apply (memH _).mpr
      change (2 : ℤ) ∣ (iter 6 k : ℤ) - (iter 6 k % 2 : ℕ)
      rw [Int.natCast_emod]
      refine ⟨(iter 6 k : ℤ) / 2, ?_⟩
      omega
    · simp [parity, rep]

  have fin_fg : AddGroup.FG ℤ := by
    exact AddGroup.fg_iff.mpr ⟨{1}, by simp, Set.finite_singleton _⟩


  intro universal
  have periodic := universal ℤ fin_fg H 2 rep transversal phi stepZ step_spec 6 parity itinerary
  apply not_periodic
  obtain ⟨N, T, hT, hperiod⟩ := periodic
  refine ⟨N, T, hT, ?_⟩
  intro k hk
  have h := congrArg Fin.val (hperiod k hk)
  simpa [parity] using h
