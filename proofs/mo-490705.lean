import OMAStatements.S_mo_490705

namespace MO490705

open Polynomial Finset Filter
open scoped Topology

private theorem interpolate (n : ℕ) (q v : Fin n → ℤ) (hq : Function.Injective q)
    (h₀ : ∀ i, q i ≠ 0) :
    ∃ P : ℤ[X], ∃ d : ℤ, P.coeff 0 = 0 ∧ 0 < d ∧ ∀ i, P.eval (q i) = d * v i := by
  let B (i : Fin n) : ℤ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (q j))
  let w (i : Fin n) := q i * (B i).eval (q i)
  let d := ∏ j : Fin n, (w j)^2
  let A (i : Fin n) := (v i * w i) * ∏ j ∈ Finset.univ.erase i, (w j)^2
  let P : ℤ[X] := X * ∑ i : Fin n, C (A i) * B i
  have evalB (i : Fin n) (x : ℤ) : (B i).eval x = ∏ j ∈ Finset.univ.erase i, (x - q j) := by
    simp [B, eval_prod]
  have hw (i : Fin n) : w i ≠ 0 := by
    dsimp only [w]
    rw [evalB]
    apply mul_ne_zero (h₀ i)
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro j hj
    exact sub_ne_zero.mpr (hq.ne (Finset.mem_erase.mp hj).1.symm)
  refine ⟨P, d, ?_, ?_, ?_⟩
  · simp [P]
  · exact Finset.prod_pos (fun i _ => sq_pos_of_ne_zero (hw i))
  · intro i
    simp only [P, eval_mul, eval_X, eval_finsetSum, eval_C]
    rw [Finset.sum_eq_single i]
    · have hs : (∏ j ∈ Finset.univ.erase i, (w j)^2) * (w i)^2 = d :=
        Finset.prod_erase_mul _ _ (Finset.mem_univ i)
      calc
        _ = v i * ((∏ j ∈ Finset.univ.erase i, (w j)^2) * (w i)^2) := by
          dsimp only [A, w]
          ring
        _ = _ := by rw [hs, mul_comm]
    · intro j _ hj
      rw [evalB]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ i⟩)
        (sub_self (q i)), mul_zero]
    · simp

private def base {n : ℕ} (i : Fin n) : ℤ := (i.val : ℤ) + 1

private theorem base_pos {n : ℕ} (i : Fin n) : 0 < base i := by
  unfold base
  positivity

private theorem base_inj {n : ℕ} : Function.Injective (base : Fin n → ℤ) := by
  intro i j h
  apply Fin.ext
  unfold base at h
  omega

private noncomputable def sample {n : ℕ} (M : ℕ) (i : Fin n) : ℝ :=
  -Real.exp (Real.log (base i : ℝ) / (2 * M : ℝ))

private theorem sample_inj {n : ℕ} {M : ℕ} (hM : 0 < M) : Function.Injective (@sample n M) := by
  intro i j h
  unfold sample at h
  have hp (i : Fin n) : 0 < (base i : ℝ) := by exact_mod_cast base_pos i
  have he := Real.exp_injective (neg_injective h)
  have hne : (2 * M : ℝ) ≠ 0 := by positivity
  have hl : Real.log (base i : ℝ) = Real.log (base j : ℝ) := (div_left_inj' hne).mp he
  exact base_inj (by exact_mod_cast (Real.strictMonoOn_log.injOn (hp i) (hp j) hl))

end MO490705

namespace MO490705

open Polynomial Finset Filter OMA.S_mo_490705
open scoped Topology

private def parity (c : ℤ) : ℕ := if 0 ≤ c then 0 else 1

private theorem parity_bound (c : ℤ) : parity c ≤ 1 := by
  unfold parity
  split <;> omega

private theorem signed_count (c : ℤ) : (-1 : ℝ) ^ parity c * (c.natAbs : ℝ) = (c : ℝ) := by
  cases c with
  | ofNat c => simp [parity]
  | negSucc c => simp [parity]

private def offset (c : ℤ) (m : ℕ) : ℕ := 2 * m + parity c

private def exponent (P : ℤ[X]) (M : ℕ) (a : Sigma fun _ : ℕ => ℕ) : ℕ :=
  (2 * M) * a.1 + offset (P.coeff a.1) a.2

private def terms (P : ℤ[X]) : Finset (Sigma fun _ : ℕ => ℕ) :=
  P.support.sigma (fun j => Finset.range (P.coeff j).natAbs)

private def allowed (P : ℤ[X]) (M : ℕ) : Finset ℕ := (terms P).image (exponent P M)

private def massBound (P : ℤ[X]) : ℕ := P.support.sup fun j => (P.coeff j).natAbs

private theorem exponent_inj (P : ℤ[X]) (M : ℕ) (hM : massBound P < M) :
    Set.InjOn (exponent P M) (terms P : Set (Sigma fun _ : ℕ => ℕ)) := by
  intro a ha b hb hab
  have hbound (p : Sigma fun _ : ℕ => ℕ) (hp : p ∈ terms P) :
      offset (P.coeff p.1) p.2 < 2 * M := by
    have hh := Finset.mem_sigma.mp hp
    have hs : (P.coeff p.1).natAbs ≤ massBound P := Finset.le_sup (f := fun j => (P.coeff j).natAbs) hh.1
    have ht := Finset.mem_range.mp hh.2
    unfold offset
    have := parity_bound (P.coeff p.1)
    omega
  have hfirst : a.1 = b.1 := by
    have hpos : 0 < 2 * M := by omega
    have h := congrArg (fun k => k / (2 * M)) hab
    simpa [exponent, Nat.mul_add_div hpos, Nat.div_eq_of_lt (hbound a ha),
      Nat.div_eq_of_lt (hbound b hb)] using h
  rcases a with ⟨j, m⟩
  rcases b with ⟨k, r⟩
  change j = k at hfirst
  subst k
  change (2 * M) * j + offset (P.coeff j) m = (2 * M) * j + offset (P.coeff j) r at hab
  have hmr : m = r := by unfold offset at hab; omega
  subst r
  rfl

private theorem exponents_positive (P : ℤ[X]) (hP : P.coeff 0 = 0) (M : ℕ) (hM : 0 < M) :
    ∀ k ∈ allowed P M, 1 ≤ k := by
  intro k hk
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
  have hj : a.1 ≠ 0 := by
    intro hz
    have hne := Polynomial.mem_support_iff.mp (Finset.mem_sigma.mp ha).1
    rw [hz, hP] at hne
    exact hne rfl
  unfold exponent
  have hpos : 0 < (2 * M) * a.1 := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hj)
  omega

private noncomputable def values {n : ℕ} (P : ℤ[X]) (M : ℕ) (i : Fin n) : ℝ :=
  ∑ j ∈ P.support, ∑ m ∈ Finset.range (P.coeff j).natAbs,
    sample M i ^ exponent P M ⟨j, m⟩

private theorem eval_allowed {n : ℕ} (P : ℤ[X]) (M : ℕ) (hM : massBound P < M) (i : Fin n) :
    evalP (allowed P M) (sample M i) = values P M i := by
  unfold evalP allowed values
  rw [Finset.sum_image (exponent_inj P M hM)]
  exact Finset.sum_sigma _ _ _

end MO490705

namespace MO490705

open Polynomial Finset Filter OMA.S_mo_490705
open scoped Topology

private theorem power_limit {n : ℕ} (i : Fin n) (j : ℕ) (c : ℤ) (m : ℕ) :
    Tendsto (fun M : ℕ => sample M i ^ ((2 * M) * j + offset c m)) atTop
      (𝓝 ((-1 : ℝ) ^ parity c * (base i : ℝ) ^ j)) := by
  have hq : 0 < (base i : ℝ) := by exact_mod_cast base_pos i
  have hdiv : Tendsto (fun M : ℕ => ((offset c m : ℝ) / 2) / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlin : Tendsto (fun M : ℕ =>
      ((j : ℝ) + ((offset c m : ℝ) / 2) / (M : ℝ)) * Real.log (base i : ℝ)) atTop
      (𝓝 ((j : ℝ) * Real.log (base i : ℝ))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hdiv).mul
      (tendsto_const_nhds (x := Real.log (base i : ℝ)))
  have hconstant : Tendsto (fun _ : ℕ => (-1 : ℝ) ^ parity c) atTop
      (𝓝 ((-1 : ℝ) ^ parity c)) := tendsto_const_nhds
  have h := hconstant.mul (Real.continuous_exp.continuousAt.tendsto.comp hlin)
  rw [Real.exp_nat_mul, Real.exp_log hq] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  symm
  rw [sample, ← neg_one_mul, mul_pow]
  have hsign : (-1 : ℝ) ^ ((2 * M) * j + offset c m) = (-1) ^ parity c := by
    rw [show (2 * M) * j + offset c m = 2 * (M * j + m) + parity c by
      unfold offset; ring, pow_add, pow_mul]
    norm_num
  rw [hsign, ← Real.exp_nat_mul]
  congr 2
  have hm : (M : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

private theorem values_limit {n : ℕ} (P : ℤ[X]) (i : Fin n) :
    Tendsto (fun M : ℕ => values P M i) atTop (𝓝 ((P.eval (base i) : ℤ) : ℝ)) := by
  have hblock (j : ℕ) :
      Tendsto (fun M : ℕ => ∑ m ∈ Finset.range (P.coeff j).natAbs,
        sample M i ^ exponent P M ⟨j, m⟩) atTop
        (𝓝 ((P.coeff j : ℝ) * (base i : ℝ) ^ j)) := by
    have h := tendsto_finsetSum (Finset.range (P.coeff j).natAbs) (fun m _ =>
      power_limit i j (P.coeff j) m)
    have he : (∑ _m ∈ Finset.range (P.coeff j).natAbs,
          (-1 : ℝ) ^ parity (P.coeff j) * (base i : ℝ)^j) =
        (P.coeff j : ℝ) * (base i : ℝ)^j := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc
        _ = ((-1 : ℝ) ^ parity (P.coeff j) * ((P.coeff j).natAbs : ℝ)) *
            (base i : ℝ)^j := by ring
        _ = _ := by rw [signed_count]
    rw [he] at h
    exact h
  have h := tendsto_finsetSum P.support (fun j _ => hblock j)
  have he : (∑ j ∈ P.support, (P.coeff j : ℝ) * (base i : ℝ)^j) = ((P.eval (base i) : ℤ) : ℝ) := by
    exact_mod_cast (Polynomial.eval_eq_sum (p := P) (x := base i)).symm
  rwa [he] at h

private theorem orders_eventually {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : ℤ[X]) (d : ℤ)
    (hd : 0 < d) (hP : ∀ i, P.eval (base i) = d * (σ i).val) :
    ∀ᶠ M : ℕ in atTop, massBound P < M ∧
      ∀ i j, σ i < σ j → values P M i < values P M j := by
  refine (eventually_gt_atTop (massBound P)).and ?_
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  by_cases hij : σ i < σ j
  · have hlt : ((P.eval (base i) : ℤ) : ℝ) < ((P.eval (base j) : ℤ) : ℝ) := by
      exact_mod_cast (show P.eval (base i) < P.eval (base j) by
        rw [hP i, hP j]
        exact mul_lt_mul_of_pos_left (by exact_mod_cast hij) hd)
    filter_upwards [(values_limit P i).eventually_lt (values_limit P j) hlt] with M h
    exact fun _ => h
  · exact Filter.Eventually.of_forall fun _ h => False.elim (hij h)

private theorem result (n : ℕ) :
    ∃ s : Fin n → ℝ, Function.Injective s ∧
      ∀ σ : Equiv.Perm (Fin n), ∃ K : Finset ℕ, (∀ k ∈ K, 1 ≤ k) ∧
        ∀ i j : Fin n, evalP K (s i) < evalP K (s j) ↔ σ i < σ j := by
  classical
  have hex (σ : Equiv.Perm (Fin n)) :=
    interpolate n base (fun i => ((σ i).val : ℤ)) base_inj (fun i => (base_pos i).ne')
  choose P d hzero hd he using hex
  have hev : ∀ᶠ M : ℕ in atTop, ∀ σ : Equiv.Perm (Fin n), massBound (P σ) < M ∧
      ∀ i j, σ i < σ j → values (P σ) M i < values (P σ) M j :=
    Filter.eventually_all.mpr (fun σ => orders_eventually σ (P σ) (d σ) (hd σ) (he σ))
  obtain ⟨M, hM, hMσ⟩ := ((eventually_gt_atTop (0 : ℕ)).and hev).exists
  refine ⟨sample M, sample_inj hM, fun σ => ?_⟩
  obtain ⟨hBound, hOrd⟩ := hMσ σ
  refine ⟨allowed (P σ) M, exponents_positive (P σ) (hzero σ) M hM, fun i j => ?_⟩
  rw [eval_allowed _ _ hBound, eval_allowed _ _ hBound]
  have hstrict : StrictMono (fun k => values (P σ) M (σ.symm k)) := by
    intro k l hkl
    exact hOrd _ _ (by simpa using hkl)
  simpa using hstrict.lt_iff_lt (a := σ i) (b := σ j)

end MO490705

/--
Integer interpolation first realizes the target ranks at positive integer
nodes. At negative sample points approaching -1, a block of distinct even
or odd powers approximates each signed integer coefficient. A common block
spacing works for all permutations because there are finitely many.
-/
theorem OMA.solution : type_of% @OMA.S_mo_490705.main := by
  exact MO490705.result
