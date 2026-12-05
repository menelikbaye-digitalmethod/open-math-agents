import OMAStatements.S_oeis_a284815

namespace OMA.R_oeis_a284815_R1
open OMA.S_oeis_a284815

lemma small_remainder {n k m : ℕ} (h : Matches n k) (lo : 2 ≤ m) (hi : m ≤ n+1) :
    k%m < 10 := by
  have j : m-2 < (Nat.digits 10 k).length := by rw [h.1]; omega
  have hh := h.2 (m-2) j
  rw [Nat.sub_add_cancel lo] at hh
  rw [hh]
  exact Nat.digits_lt_base (by decide) (List.getElem_mem j)

/-- All candidates of at least 39 digits must end in zero. -/
lemma zero_last {n k : ℕ} (hn : 39 ≤ n) (h : Matches n k) : k%10=0 := by
  have hk : k ≠ 0 := by intro he; have := h.1; simp [he] at this; omega
  have hd := Nat.digits_eq_cons_digits_div (by decide : 1<10) hk
  have hk' : k/10 ≠ 0 := by
    intro he
    have eq := h.1
    rw [hd,he] at eq
    simp at eq
    omega
  have hd' := Nat.digits_eq_cons_digits_div (by decide : 1<10) hk'
  have h0 := h.2 0 (by rw [h.1]; omega)
  have h1 := h.2 1 (by rw [h.1]; omega)
  simp only [hd,List.getElem_cons_zero] at h0
  simp only [hd,List.getElem_cons_succ,hd',List.getElem_cons_zero] at h1
  have a := small_remainder (m:=30) h (by decide) (by omega)
  have b := small_remainder (m:=40) h (by decide) (by omega)
  have eq30 : k%30=k%10 := by omega
  have eq40 : k%40=k%10 := by omega
  omega

/-- A modulus at least ten and its multiples have identical remainders whenever they occur. -/
lemma equal_remainders {n k d m : ℕ} (h : Matches n k) (hd : 10 ≤ d)
    (dvd : d ∣ m) (hm : 2 ≤ m) (hu : m ≤ n+1) : k%d=k%m := by
  have rr := small_remainder h hm hu
  simpa only [Nat.mod_eq_of_lt (show k%m<d by omega)] using (Nat.mod_mod_of_dvd k dvd).symm

lemma short_divides {n k d : ℕ} (h : Matches n k) (hn : 39 ≤ n)
    (hd : 10 ≤ d) (hu : 4*d ≤ n+1) : d ∣ k := by
  have z := zero_last hn h
  have d30 : 30 ∣ k := Nat.dvd_of_mod_eq_zero ((equal_remainders (d:=10) (m:=30) h (by decide) (by decide) (by decide) (by omega)).symm.trans z)
  have d40 : 40 ∣ k := Nat.dvd_of_mod_eq_zero ((equal_remainders (d:=10) (m:=40) h (by decide) (by decide) (by decide) (by omega)).symm.trans z)
  have common (t : ℕ) (ht : 1 ≤ t) (hv : t ≤ 4) (div : t ∣ k) : t ∣ k%d := by
    have hm := equal_remainders (m:=t*d) h hd (dvd_mul_left d t)
      (by nlinarith) (by nlinarith)
    rw [hm]
    exact (Nat.dvd_mod_iff (dvd_mul_right t d)).mpr div
  have r3 := common 3 (by decide) (by decide) (dvd_trans (by decide : 3 ∣ 30) d30)
  have r4 := common 4 (by decide) (by decide) (dvd_trans (by decide : 4 ∣ 40) d40)
  have r := small_remainder (m:=d) h (by omega) (by omega)
  exact Nat.dvd_of_mod_eq_zero (by omega)

lemma leading_nonzero {n k : ℕ} (h : Matches n k) (hn : 0<n) : k%(n+1) ≠ 0 := by
  have hk : k ≠ 0 := by intro e; have := h.1; simp [e] at this; omega
  have j : n-1 < (Nat.digits 10 k).length := by rw [h.1]; omega
  have hh := h.2 (n-1) j
  rw [show n-1+2=n+1 by omega] at hh
  have last := Nat.getLast_digit_ne_zero 10 hk
  rw [List.getLast_eq_getElem] at last
  simpa only [hh,h.1] using last

/-- Above the finite initial range, the leading modulus is a prime or twice or three times a prime. -/
lemma length_shape {n k : ℕ} (h : Matches n k) (hn : 324 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ (n+1=p ∨ n+1=2*p ∨ n+1=3*p) := by
  let N := n+1
  have ex : ∃ d : ℕ, 10 ≤ d ∧ d ∣ N := ⟨N,by dsimp [N]; omega,dvd_refl _⟩
  let d := Nat.find ex
  obtain ⟨hd,dd⟩ : 10 ≤ d ∧ d ∣ N := Nat.find_spec ex
  have small (t : ℕ) (ht : t<d) (dv : t ∣ d) : t ≤ 9 := by
    by_contra! bad
    have := Nat.find_min ex ht ⟨by omega,dvd_trans dv dd⟩
    contradiction
  have h4 : N<4*d := by
    by_contra! hu
    have dk := short_divides h (by omega) hd hu
    have e := equal_remainders (m:=N) h hd dd (by dsimp [N]; omega) le_rfl
    exact leading_nonzero h (by omega) (e.symm.trans (Nat.mod_eq_zero_of_dvd dk))
  have prime : d.Prime := by
    by_contra np
    obtain ⟨a,b,ha,hb,ab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp np
    have da := small a ha ⟨b,ab.symm⟩
    have db := small b hb ⟨a,by rw [← ab,Nat.mul_comm]⟩
    have d81 : d ≤ 81 := by simpa only [← ab] using Nat.mul_le_mul da db
    dsimp [N] at h4
    omega
  obtain ⟨m,hm⟩ := dd
  have m4 : m<4 := by nlinarith
  change ∃ p, p.Prime ∧ (N=p ∨ N=2*p ∨ N=3*p)
  refine ⟨d,prime,?_⟩
  interval_cases m <;> simp_all [N, Nat.mul_comm]

open Finset Filter
open scoped Topology

/-- A quantitative bound for the number of lengths with any witness at all. -/
lemma count_bound (N : ℕ) :
    Set.ncard {n : ℕ | n<N ∧ ∃ k, Matches n k} ≤ 324 + 3*N.primeCounting := by
  classical
  let B := (N.primesLE ×ˢ (Icc 1 3 : Finset ℕ)).image (fun v => v.2*v.1-1)
  let good := (range N).filter fun n => ∃ k, Matches n k
  have enc : good ⊆ range 324 ∪ B := by
    intro n hn
    obtain ⟨hN,k,h⟩ := mem_filter.mp hn
    have nN := mem_range.mp hN
    by_cases tiny : n<324
    · exact mem_union_left _ (mem_range.mpr tiny)
    obtain ⟨p,hp,forms⟩ := length_shape h (by omega)
    apply mem_union_right
    have aux (j : ℕ) (hj : j ∈ Icc 1 3) (e : n+1=j*p) (hple : p≤N) : n∈B := by
      apply mem_image.mpr
      exact ⟨(p,j),mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hple,hp⟩,hj⟩,by dsimp; omega⟩
    rcases forms with e | e | e
    · exact aux 1 (by decide) (by omega) (by omega)
    · exact aux 2 (by decide) e (by omega)
    · exact aux 3 (by decide) e (by omega)
  have eqv : {n : ℕ | n<N ∧ ∃ k, Matches n k} = (good : Set ℕ) := by ext; simp [good]
  rw [eqv,Set.ncard_coe_finset]
  calc
    good.card ≤ (range 324 ∪ B).card := card_le_card enc
    _ ≤ (range 324).card + B.card := card_union_le ..
    _ ≤ 324 + 3*N.primeCounting := by
      have v : B.card ≤ (N.primesLE ×ˢ (Icc 1 3 : Finset ℕ)).card := card_image_le
      simpa [card_product,Nat.primesLE_card_eq_primeCounting,Nat.mul_comm] using Nat.add_le_add_left v 324

/-- The conjectured exclusion holds for a set of lengths of natural density one. -/
lemma density_zero :
    Tendsto (fun N : ℕ => (Set.ncard {n : ℕ | n<N ∧ ∃ k, Matches n k} : ℝ) / N)
      atTop (𝓝 0) := by
  have pi_bound := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have loglim := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop
  have lim1 : Tendsto (fun N : ℕ => (324:ℝ)/N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (324:ℝ))).mul (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have lim2 : Tendsto (fun N : ℕ => 3*(Real.log 4+1)*(Real.log (N:ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3*(Real.log 4+1)))).mul loglim
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ (by simpa using lim1.add lim2)
  filter_upwards [pi_bound,eventually_ge_atTop 2] with N hn hN
  simp only [Nat.floor_natCast] at hn
  have npos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have bound : (Set.ncard {n : ℕ | n<N ∧ ∃ k, Matches n k} : ℝ) ≤
      324 + 3*(N.primeCounting:ℝ) := by exact_mod_cast count_bound N
  change _ ≤ 324/(N:ℝ) + 3*(Real.log 4+1)*(Real.log (N:ℝ))⁻¹
  apply (div_le_iff₀ npos).mpr
  calc
    _ ≤ _ := bound
    _ ≤ 324+3*((Real.log 4+1)*(N:ℝ)/Real.log (N:ℝ)) := by linarith
    _ = _ := by field_simp

/-- The finite range accessible to explicit digit and lattice certificates. -/
def H1 : Prop := ∀ n k : ℕ, 15 ≤ n → n ≤ 1000 → ¬ Matches n k

/-- The remaining lengths have leading modulus p, 2p, or 3p. All small moduli in the given
interval must divide any candidate, a condition usable before testing its decimal digits. -/
def H2 : Prop := ∀ n k p : ℕ, 1000 < n → p.Prime →
    (n+1=p ∨ n+1=2*p ∨ n+1=3*p) → (∀ d : ℕ, 10 ≤ d → 4*d ≤ n+1 → d ∣ k) →
    ¬ Matches n k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284815.main := by
  intro hsmall hlarge n hn k h
  by_cases small : n ≤ 1000
  · exact hsmall n k hn small h
  obtain ⟨p,hp,shape⟩ := length_shape h (by omega)
  exact hlarge n k p (by omega) hp shape (fun _ hd hu => short_divides h (by omega) hd hu) h

end OMA.R_oeis_a284815_R1
