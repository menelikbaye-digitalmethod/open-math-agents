import OMAStatements.S_mo_504722
import Mathlib

open Finset OMA.S_mo_504722
open Classical in
private noncomputable def cut (P : Set ℕ) (N : ℕ) := (range N).filter (· ∈ P)

private lemma mem_cut {P : Set ℕ} {N n : ℕ} : n ∈ cut P N ↔ n<N ∧ n ∈ P := by
  classical
  simp [cut]

private def Thin (P : Set ℕ) : Prop := ∀ k : ℕ, ∃ C : ℕ, ∀ N : ℕ, k * (cut P N).card ≤ N+C

private lemma cut_mono {P Q : Set ℕ} {N T : ℕ} (h : P ⊆ Q) (h' : N ≤ T) : cut P N ⊆ cut Q T := by
  classical
  intro n hn
  simp only [cut,mem_filter, mem_range] at hn ⊢
  exact ⟨hn.1.trans_le h', h hn.2⟩

private lemma cut_union_le (P Q : Set ℕ) (N : ℕ) : (cut (P ∪ Q) N).card ≤ (cut P N).card + (cut Q N).card := by
  classical
  have : cut (P ∪ Q) N = cut P N ∪ cut Q N := by ext; simp [cut,and_or_left]
  rw [this]; exact card_union_le _ _

private lemma thin_union {P Q : Set ℕ} (hP : Thin P) (hQ : Thin Q) : Thin (P ∪ Q) := by
  intro k
  obtain ⟨C,hC⟩ := hP (2*k); obtain ⟨D,hD⟩ := hQ (2*k)
  exact ⟨C+D,fun N => by nlinarith [Nat.mul_le_mul_left k (cut_union_le P Q N),hC N,hD N]⟩

private lemma rev_lt (b n : ℕ) (hb : 1 < b) : rev b n < b^(Nat.digits b n).length := by
  unfold rev
  simpa using Nat.ofDigits_lt_base_pow_length (l:=(Nat.digits b n).reverse) hb (by simpa using fun d hd => Nat.digits_lt_base hb (b:=b) (m:=n) (d:=d) hd)

private lemma rev_inj {b n m : ℕ} (hb : 1 < b) (hl : (Nat.digits b n).length = (Nat.digits b m).length) (he : rev b n = rev b m) : n=m := by
  have h := Nat.ofDigits_inj_of_len_eq hb (L1:=(Nat.digits b n).reverse) (L2:=(Nat.digits b m).reverse) (by simpa) (by simpa using fun d hd => Nat.digits_lt_base (m:=n) (d:=d) hb hd) (by simpa using fun d hd => Nat.digits_lt_base (m:=m) (d:=d) hb hd) he
  simpa [Nat.ofDigits_digits] using congrArg (fun L : List ℕ => Nat.ofDigits b L.reverse) h

private lemma annulus {b : ℕ} (hb : 1 < b) (P : Set ℕ) (t : ℕ) :
    (cut ((rev b) ⁻¹' P) (b^(t+1))).card ≤ (cut ((rev b) ⁻¹' P) (b^t)).card + (cut P (b^(t+1))).card := by
  classical
  let S := cut ((rev b) ⁻¹' P) (b^(t+1)); let T := cut ((rev b) ⁻¹' P) (b^t)
  have len : ∀ n ∈ S \ T, (Nat.digits b n).length = t+1 := by
    intro n hn
    simp only [S,T,cut,mem_sdiff,mem_filter,mem_range,Set.mem_preimage] at hn
    have h₁ := (Nat.digits_length_le_iff hb n).2 hn.1.1
    have h₂ : ¬ (Nat.digits b n).length ≤ t := fun h => hn.2 ⟨(Nat.digits_length_le_iff hb n).1 h,hn.1.2⟩
    omega
  have h := card_le_card_of_injOn (s:=S \ T) (t:=cut P (b^(t+1))) (rev b) (by
    intro n hn; have hlen := len n hn
    exact mem_filter.mpr ⟨mem_range.mpr (hlen ▸ rev_lt b n hb), (mem_filter.mp (mem_sdiff.mp hn).1).2⟩) (by intro a ha b' hb' h; exact rev_inj hb ((len a ha).trans (len b' hb').symm) h)
  have hcard : S.card ≤ (S \ T).card + T.card := by simpa using card_le_card (show S ⊆ (S \ T) ∪ T by intro x hx; by_cases h : x ∈ T <;> simp [h,hx]) |>.trans (card_union_le _ _)
  change S.card ≤ T.card + _; omega

private lemma thin_rev {P : Set ℕ} (hP : Thin P) {b : ℕ} (hb : 1 < b) : Thin ((rev b) ⁻¹' P) := by
  classical
  intro k
  let K := k*(4*b)
  obtain ⟨C,hC⟩ := hP K
  have bound (t : ℕ) : K*(cut ((rev b) ⁻¹' P) (b^t)).card ≤ 4*b^t + K*(b^(C+1)) := by
    induction t with
    | zero =>
      simp only [pow_zero]
      have h₁ : (cut ((rev b) ⁻¹' P) 1).card ≤ 1 := by simpa [cut] using (card_filter_le (range 1) (fun x => x ∈ (rev b) ⁻¹' P))
      have h₂ : 1 ≤ b^(C+1) := Nat.one_le_pow _ _ (by omega)
      nlinarith [Nat.mul_le_mul_left K (h₁.trans h₂)]
    | succ t ih =>
      by_cases h : b^(t+1) ≤ b^(C+1)
      · have hc : (cut ((rev b) ⁻¹' P) (b^(t+1))).card ≤ b^(t+1) := by simpa [cut] using (card_filter_le (s:=range (b^(t+1))) (p:=fun x => x ∈ (rev b) ⁻¹' P))
        nlinarith [Nat.mul_le_mul_left K (hc.trans h)]
      · have hbig : C ≤ b^(t+1) := (C.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ b) C)).trans ((Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_succ C)).trans (le_of_not_ge h))
        have ha := Nat.mul_le_mul_left K (annulus hb P t)
        have ha' := hC (b^(t+1)); have hd : 2*b^t ≤ b^(t+1) := by rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (b^t) (by omega : 2 ≤ b)]
        nlinarith
  refine ⟨K*(b^(C+1)),fun N => ?_⟩
  by_cases hz : N=0
  · simp [hz,cut]
  let t := (Nat.digits b N).length
  have hc := card_le_card (cut_mono (P:=(rev b) ⁻¹' P) (Set.Subset.rfl) (Nat.lt_base_pow_length_digits (m:=N) hb).le)
  have hu := Nat.base_pow_length_digits_le b N hb hz
  have hbound := bound t
  change b^t ≤ b*N at hu
  change _ ≤ (cut ((rev b) ⁻¹' P) (b^t)).card at hc
  dsimp [K] at hbound ⊢
  apply Nat.le_of_mul_le_mul_left (c:=4*b) _ (by omega)
  have hlarge := Nat.mul_le_mul_right (k*(4*b)*b^(C+1)) (by omega : 1 ≤ 4*b)
  nlinarith [Nat.mul_le_mul_left (k*(4*b)) hc]


private lemma cop_blocks (D N K : ℕ) (h : 0<D) (hN : N ≤ K*D) :
    (cut {n | D.Coprime n} N).card ≤ K*D.totient := by
  classical
  rw [Nat.totient_eq_card_coprime, ← card_range K, ← card_product]
  apply card_le_card_of_injOn (fun n => (n/D,n%D))
  · intro n hn
    obtain ⟨hlt,hc⟩ := mem_cut.mp hn
    apply mem_product.mpr; refine ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul h).mpr (hlt.trans_le hN)),mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ h),?_⟩⟩
    change D.Coprime n at hc
    have hh := (Nat.coprime_add_mul_left_right D (n%D) (n/D)); rw [Nat.mod_add_div] at hh; exact hh.mp hc
  · intro x hx y hy hxy; have h₁ := congrArg Prod.fst hxy; have h₂ := congrArg Prod.snd hxy
    dsimp at h₁ h₂; calc x = x%D+D*(x/D) := (Nat.mod_add_div x D).symm
                        _ = y := by rw [h₁,h₂,Nat.mod_add_div]

private lemma small_phi (k : ℕ) : ∃ D : ℕ, 0 < D ∧ k*D.totient ≤ D := by
  classical
  obtain ⟨q,hq⟩ := exists_nat_gt (Real.exp (k:ℝ))
  have hh : (k:ℝ) ≤ harmonic q := by
    calc (k:ℝ) = Real.log (Real.exp (k:ℝ)) := (Real.log_exp _).symm
         _ ≤ Real.log (q+1:ℕ) := Real.log_le_log (Real.exp_pos _) (by push_cast; linarith)
         _ ≤ _ := log_add_one_le_harmonic q
  let D := q.factorial*q.factorial
  have hD : 0 < D := Nat.mul_pos q.factorial_pos q.factorial_pos
  have sub : Icc 1 q ⊆ D.divisors := by
    intro j hj; obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_factorial hj₁ hj₂) (dvd_mul_right _ _),hD.ne'⟩
  have tot (j : ℕ) (hj : j ∈ Icc 1 q) : (D.totient : ℚ)*(j:ℚ)⁻¹ ≤ (D/j).totient := by
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    have hd := Nat.dvd_of_mem_divisors (sub hj)
    have eq : j*(D/j) = D := Nat.mul_div_cancel' hd
    have hp : 0 < D/j := Nat.div_pos (Nat.le_of_dvd hD hd) hj₁
    have hs : (range D).filter (Nat.Coprime D) ⊆ cut {n | (D/j).Coprime n} D := by
      intro n hn; obtain ⟨hn',hc⟩ := mem_filter.mp hn
      exact mem_cut.mpr ⟨mem_range.mp hn',hc.coprime_dvd_left (Nat.div_dvd_of_dvd hd)⟩
    have he := (card_le_card hs).trans (cop_blocks (D/j) D j hp eq.ge)
    rw [← Nat.totient_eq_card_coprime] at he
    rw [← div_eq_mul_inv]; apply (div_le_iff₀ (by exact_mod_cast (by omega : 0<j))).mpr
    exact_mod_cast he.trans_eq (Nat.mul_comm _ _)
  have hs : D.totient * harmonic q ≤ (D:ℚ) := by
    rw [harmonic_eq_sum_Icc, Finset.mul_sum]
    refine (Finset.sum_le_sum tot).trans ?_
    exact_mod_cast calc ∑ j ∈ Icc 1 q, (D/j).totient ≤ ∑ j ∈ D.divisors, (D/j).totient := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
                        _ = D := by rw [Nat.sum_div_divisors, Nat.sum_totient]
  refine ⟨D,hD,?_⟩
  have hh' : (k:ℚ) ≤ harmonic q := by exact_mod_cast hh
  exact_mod_cast (show (k:ℚ)*(D.totient:ℚ) ≤ D by nlinarith [mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α:=ℚ) D.totient)])

private lemma rev_div_lt {n b : ℕ} (hn : 0<n) (hb : 1<b) (hd : b ∣ n) : rev b n < n := by
  have hq : n/b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)).ne'
  have hr : rev b n = rev b (n/b) := by unfold rev; rw [Nat.digits_of_two_le_of_pos hb hn,Nat.mod_eq_zero_of_dvd hd,Nat.ofDigits_reverse_zero_cons]
  rw [hr]
  exact (rev_lt b (n/b) hb).trans_le ((Nat.base_pow_length_digits_le b _ hb hq).trans (Nat.mul_div_le n b))

private lemma lb_spec {n : ℕ} (hn : 1 < n) : lb n ∈ {b : ℕ | 2 ≤ b ∧ rev b n < n} := by
  apply Nat.sInf_mem; exact ⟨n,hn,rev_div_lt (by omega) hn (dvd_refl _)⟩

private lemma rev_pos {n b : ℕ} (hn : 0<n) (hb : 1<b) : 0 < rev b n := by
  have pos : ∀ (L : List ℕ), 0 < Nat.ofDigits b L ↔ ∃ d ∈ L, 0 < d := by
    intro L; induction L with
    | nil => simp
    | cons d L ih => simp [Nat.ofDigits_cons, mul_pos_iff_of_pos_left (by omega : 0<b), ih]
  unfold rev
  apply (pos _).2
  simpa using (pos (Nat.digits b n)).1 (by simpa [Nat.ofDigits_digits] using hn)

private lemma thin_comp {P : Set ℕ} (hP : Thin P) : Thin (f ⁻¹' P) := by
  classical
  intro k
  obtain ⟨D,hD,hphi⟩ := small_phi (2*k)
  let S (b : ℕ) : Set ℕ := if 1<b then (rev b) ⁻¹' P else ∅
  have emptyThin : Thin ∅ := fun k => ⟨0,by simp [cut]⟩
  have hS (b : ℕ) : Thin (S b) := by dsimp [S]; split <;> first | exact thin_rev hP (by assumption) | exact emptyThin
  have hfinite (s : Finset ℕ) : Thin (⋃ b ∈ s, S b) := by
    induction s using Finset.induction_on with
    | empty => simpa using emptyThin
    | insert b s h ih => simpa using thin_union (hS b) ih
  let U := ⋃ b ∈ range (D+1), S b
  obtain ⟨C,hC⟩ := hfinite (range (D+1)) (2*k)
  let Q : Set ℕ := {n | D.Coprime n}
  have hQ (N : ℕ) : 2*k*(cut Q N).card ≤ N+D := by
    have ha := Nat.mul_le_mul_left (2*k) (cop_blocks D N (N/D+1) hD (by nlinarith [Nat.mod_lt N hD,Nat.mod_add_div N D]))
    have hb := Nat.mul_le_mul_left (N/D+1) hphi
    dsimp [Q]; nlinarith [Nat.div_mul_le_self N D]
  have sub : f ⁻¹' P ⊆ U ∪ Q ∪ {0,1} := by
    intro n hn; by_cases h : 1<n
    · by_cases hc : D.Coprime n
      · exact Or.inl (Or.inr hc)
      apply Or.inl; apply Or.inl
      let b := D.gcd n
      have hb : 1 < b := by have : 0 < b := Nat.gcd_pos_of_pos_left n hD; change ¬ b = 1 at hc; omega
      have hl := lb_spec h
      have hlb : lb n ≤ b := Nat.sInf_le (show b ∈ {b | 2 ≤ b ∧ rev b n < n} from ⟨hb,rev_div_lt (by omega) hb (Nat.gcd_dvd_right D n)⟩)
      have hd : b ≤ D := Nat.le_of_dvd hD (Nat.gcd_dvd_left _ _)
      apply Set.mem_iUnion.mpr; refine ⟨lb n,Set.mem_iUnion.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
      have hh : 1 < lb n := hl.1
      simpa [S,hh,f] using hn
    · exact Or.inr (by simp; omega)
  refine ⟨C+D+2*k,fun N => ?_⟩
  have hsmall : (cut ({0,1}:Set ℕ) N).card ≤ 2 := by
    calc _ ≤ ({0,1}:Finset ℕ).card := card_le_card (by intro n hn; simpa using (mem_cut.mp hn).2)
         _ = 2 := by decide
  have ha := card_le_card (cut_mono sub (le_refl N))
  have hb := cut_union_le (U ∪ Q) {0,1} N; have hc := cut_union_le U Q N
  have hd : (cut (f ⁻¹' P) N).card ≤ (cut U N).card + (cut Q N).card + 2 := by omega
  have hh := hC N; change 2*k*(cut U N).card ≤ _ at hh
  nlinarith [Nat.mul_le_mul_left k hd, hQ N]

private lemma hit_one (n : ℕ) (hn : 0<n) : ∃ j, f^[j] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=1
    · exact ⟨0,h⟩
    have hs := lb_spec (by omega : 1<n)
    obtain ⟨j,hj⟩ := ih (f n) hs.2 (rev_pos hn hs.1)
    exact ⟨j+1,by simpa [Function.iterate_succ_apply] using hj⟩

private lemma thin_hit (M : ℕ) : Thin {n | ∃ j ≤ M, f^[j] n = 1} := by
  classical
  have hsingle : Thin ({1} : Set ℕ) := by
    intro k; refine ⟨k,fun N => ?_⟩
    have hs : (cut ({1}:Set ℕ) N).card ≤ ({1}:Finset ℕ).card := card_le_card (by intro n hn; simpa using (mem_cut.mp hn).2)
    simp at hs; nlinarith [Nat.mul_le_mul_left k hs]
  induction M with
  | zero => simpa using hsingle
  | succ M ih =>
    have he : {n | ∃ j ≤ M+1, f^[j] n = 1} = ({1}:Set ℕ) ∪ (f ⁻¹' {n | ∃ j ≤ M, f^[j] n=1}) := by
      ext n; constructor
      · rintro ⟨j,hj,he⟩; cases j with
        | zero => exact Or.inl he
        | succ j => exact Or.inr ⟨j, by omega, by simpa [Function.iterate_succ_apply] using he⟩
      · rintro (h|⟨j,hj,he⟩)
        · exact ⟨0,by omega,h⟩
        · exact ⟨j+1,by omega,by simpa [Function.iterate_succ_apply] using he⟩
    rw [he]; exact thin_union hsingle (thin_comp ih)

theorem OMA.solution : type_of% @OMA.S_mo_504722.main := by
  classical
  intro M; by_contra! h
  obtain ⟨C,hC⟩ := thin_hit M 2
  let N := C+5
  have hc : (range N).erase 0 ⊆ cut {n | ∃ j ≤ M, f^[j] n=1} N := by
    intro n hn; obtain ⟨hn,hr⟩ := mem_erase.mp hn
    exact mem_cut.mpr ⟨mem_range.mp hr,⟨a n,h n,Nat.sInf_mem (hit_one n (by omega))⟩⟩
  have hh := card_le_card hc
  rw [card_erase_of_mem (mem_range.mpr (by dsimp [N]; omega)), card_range] at hh
  have hb := hC N; dsimp [N] at *; omega
