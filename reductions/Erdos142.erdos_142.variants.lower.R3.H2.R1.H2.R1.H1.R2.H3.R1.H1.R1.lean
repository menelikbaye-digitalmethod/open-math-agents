import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1
import Mathlib

/-! OpenAI supplied the progression mathematics. Thomas Fredrickson with Codex supplied the fixed-maximizer bridge and dyadic potential argument. The finite Szemerédi theorem is by Gabriel Dahia. The Gowers parent reduction is by @DPS0340. -/
open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3 Real MvPolynomial Set
open scoped NNReal BigOperators
open Filter
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1

def H1 : Prop :=
∀ k : ℕ, 5 ≤ k → 
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∃ A K B D T : ℝ, 1 < A ∧ 2 ≤ K ∧ 0 < B ∧ 0 < D ∧
  ∀ (N : ℕ), 1 < N → 0 < Erdos142.r k N →
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = Erdos142.r k N ∧
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S) ∧
  let α := (S.card : ℝ) / N
  let p := max 2 (log (2*N/(S.card : ℝ)))
  let t := 1/(4*log K)
  let β := 1-t*log 2/2
  T < p →
  p^β + log 2 ≤ log (log N) → ∃ (d M a q : ℕ) (U : ℝ) (g : ℕ → ℝ), patch d U g ∧ 0 < q ∧
    (∀ i < M, a+q*i < N) ∧ 1 ≤ U ∧ log N-U ≤ log M ∧
    log (d+1 : ℝ) ≤ B*log (2+p) ∧ log U ≤ D*p^(1/4 : ℝ)*log (2+p) ∧
    exp (-U) ≤ 𝔼 i : Fin M, ((if a+q*i.val+1 ∈ S then 1 else 0) -
      A^(2^⌊t*log p⌋₊)/2*α) * g i.val

def H2 : Prop :=
∀ k : ℕ, 5 ≤ k → 
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∀ A K B D : ℝ, 1 < A → 2 ≤ K → 0 < B → 0 < D →
  ∃ T Cmin : ℝ, ∀ (N : ℕ) (S : Finset ℕ), 
  let α := (S.card : ℝ) / N
  let p := max 2 (log (2*N/(S.card : ℝ)))
  let t := 1/(4*log K)
  let β := 1-t*log 2/2
  1 < N → S.Nonempty → S ⊆ Finset.Icc 1 N →
  (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S) → S.card = Erdos142.r k N → T < p →
  p^β+Cmin ≤ log (log N) → (∃ (d M a q : ℕ) (U : ℝ) (g : ℕ → ℝ), patch d U g ∧ 0 < q ∧
    (∀ i < M, a+q*i < N) ∧ 1 ≤ U ∧ log N-U ≤ log M ∧
    log (d+1 : ℝ) ≤ B*log (2+p) ∧ log U ≤ D*p^(1/4 : ℝ)*log (2+p) ∧
    exp (-U) ≤ 𝔼 i : Fin M, ((if a+q*i.val+1 ∈ S then 1 else 0) -
      A^(2^⌊t*log p⌋₊)/2*α) * g i.val) →
  ∃ M : ℕ, 1 < M ∧ 0 < Erdos142.r k M ∧
    let m := max 2 (log (2*M/(Erdos142.r k M : ℝ)))
    m+1 ≤ p ∧ log (log N) - p^β ≤ log (log M) - m^β

def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ T : ℝ, ∀ᶠ m : ℕ in atTop, 0 < r k m →
    T < max 2 (log (2*(m:ℝ)/(r k m:ℝ)))

lemma beta_range {K : ℝ} (hK : 2≤K) :
    0 < 1-1/(4*log K)*log 2/2 ∧ 1-1/(4*log K)*log 2/2 < 1 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hKlog : log 2 ≤ log K := log_le_log (by norm_num) hK
  have hKpos := hl.trans_le hKlog
  have hfrac : 0 < 1/(4*log K)*log 2 := by positivity
  have hupper : 1/(4*log K)*log 2 ≤ 1 := by
    rw [one_div,inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (by linarith)
  constructor <;> linarith

lemma lower_level {n j l : ℕ} (hn : 0<n) (hj : 0<j) (hjl : j≤l) :
    max 2 (log (2*(n:ℝ)/(l:ℝ))) ≤ max 2 (log (2*(n:ℝ)/(j:ℝ))) := by
  have hl : 0 < l := hj.trans_le hjl
  apply max_le_max_left
  apply log_le_log (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hj) (by exact_mod_cast hjl)

lemma descend {p : ℕ → ℝ} {good : ℕ → Prop} {b : ℝ}
    (step : ∀ n, good n → b<p n → ∃ m, good m ∧ p m+1≤p n) (n : ℕ) (hn : good n) :
    ∃ m, good m ∧ p m≤b := by
  have go (j : ℕ) : ∀ n, good n → p n≤b+j → ∃ m, good m ∧ p m≤b := by
    induction j with
    | zero => intro k hx hk; exact ⟨k,hx,by simpa using hk⟩
    | succ j ih =>
      intro k hx hk
      by_cases h : p k≤b
      · exact ⟨k,hx,h⟩
      obtain ⟨m,hm,hp⟩ := step k hx (lt_of_not_ge h)
      exact ih m hm (by push_cast at hk; linarith)
  obtain ⟨j,hj⟩ := exists_nat_ge (p n-b)
  exact go j n hn (by linarith)

lemma density_rate {k : ℕ} {β C : ℝ} (hβ : 0<β) (hβ' : β<1)
    (bound : ∀ n : ℕ, 1<n → 0<r k n →
      log (log (n:ℝ)) ≤ (max 2 (log (2*(n:ℝ)/(r k n:ℝ))))^β+C) :
    ∃ A c : ℝ, 1<A ∧ 0<c ∧ ∀ᶠ n : ℕ in atTop, let M : ℕ := 2^n
      (r k M:ℝ) ≤ ((M:ℝ)/2)*exp (-c*(log (log M))^A) := by
  let A := β⁻¹
  have hA : 1<A := (one_lt_inv₀ hβ).mpr hβ'
  let c := (1/2:ℝ)^A / 2
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨A,c,hA,hc,?_⟩
  have sizes : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop j] with n hn
    exact hn.trans n.lt_two_pow_self.le
  have logs := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp sizes))
  have pow := (tendsto_rpow_atTop (by linarith : 0<A)).comp logs
  filter_upwards [sizes.eventually (eventually_ge_atTop 2),
    logs.eventually (eventually_ge_atTop (max 0 (2*C))),
    pow.eventually (eventually_ge_atTop ((2+log 4)/c))] with n hsize hL hlarge
  let M : ℕ := 2^n
  let L := log (log (M:ℝ))
  let rM := r k M
  let p := max 2 (log (2*(M:ℝ)/(rM:ℝ)))
  change 2 ≤ M at hsize
  change max 0 (2*C) ≤ L at hL
  change (2+log 4)/c ≤ L^A at hlarge
  change (rM:ℝ) ≤ (M:ℝ)/2*exp (-c*L^A)
  by_cases hr : rM=0
  · rw [hr,Nat.cast_zero]; positivity
  have hrR : 0<(rM:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hM : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hbudget : L ≤ p^β+C := bound M (by omega) (Nat.pos_of_ne_zero hr)
  have hL0 := (le_max_left _ _).trans hL
  have hL2 := (le_max_right _ _).trans hL
  have hp : 0≤p := (by norm_num : (0:ℝ)≤2).trans (le_max_left _ _)
  have hhalf : (1/2:ℝ)*L ≤ p^β := by linarith
  have raised := rpow_le_rpow (mul_nonneg (by norm_num : (0:ℝ)≤1/2) hL0) hhalf
    (by linarith : 0≤A)
  rw [mul_rpow (by norm_num : (0:ℝ)≤1/2) hL0] at raised
  change (1/2:ℝ)^A*L^A ≤ (p^β)^β⁻¹ at raised
  rw [rpow_rpow_inv hp hβ.ne'] at raised
  have large := (div_le_iff₀ hc).mp hlarge
  have h4 := log_pos (by norm_num : (1:ℝ)<4)
  have level : log 4+c*L^A ≤ p := by dsimp only [c] at *; linarith
  have bigger : 2<p := by dsimp only [c] at *; linarith
  have eq : p=log (2*(M:ℝ)/(rM:ℝ)) := max_eq_right (by
    by_contra! lt
    exact (not_lt_of_ge (le_of_eq (max_eq_left lt.le))) bigger)
  rw [eq] at level
  have lifted := exp_le_exp.mpr level
  rw [exp_add,exp_log (by norm_num : (0:ℝ)<4),exp_log (by positivity)] at lifted
  rw [le_div_iff₀ hrR] at lifted
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [lifted,mul_comm (exp (c*L^A)) (rM:ℝ)] 

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1.H1 := by
  classical
  intro source reset fixed k hk
  obtain ⟨A,K,B,D,Ts,hA,hK,hB,hD,choose⟩ := source k hk
  obtain ⟨Tr,Cr,convert⟩ := reset k hk A K B D hA hK hB hD
  let β := 1-1/(4*log K)*log 2/2
  have hb : 0<β ∧ β<1 := beta_range hK
  let T := max Ts Tr
  obtain ⟨limit,terminal⟩ := eventually_atTop.mp (fixed k hk T)
  let l := max 2 limit
  let C := max (max Cr (log 2)) (log (log (l:ℝ)))
  let level (m : ℕ) := max 2 (log (2*(m:ℝ)/(r k m:ℝ)))
  let good (m : ℕ) : Prop := 1 < m ∧ 0 < r k m ∧ (level m)^β+C ≤ log (log (m:ℝ))
  have step (n : ℕ) (hg : good n) (ht : T<level n) :
      ∃ m, good m ∧ level m+1≤level n := by
    obtain ⟨hn,hr,room⟩ := hg
    obtain ⟨S,sub,card,free,score⟩ := choose n hn hr
    have hne := Finset.card_pos.mp (card.symm ▸ hr)
    have h1 : Ts<level n := (le_max_left _ _).trans_lt ht
    have h2 : Tr<level n := (le_max_right _ _).trans_lt ht
    have capacity := (le_max_right Cr (log 2)).trans (le_max_left (max Cr (log 2)) (log (log (l:ℝ))))
    have enough := (le_max_left Cr (log 2)).trans (le_max_left (max Cr (log 2)) (log (log (l:ℝ))))
    obtain ⟨m,hm,hrm,drop,retain⟩ := convert n S hn hne sub free card
      (by simpa only [card,level] using h2)
      (by rw [card]; exact (add_le_add_right enough _).trans room)
      (score (by simpa only [card,level] using h1)
        (by rw [card]; exact (add_le_add_right capacity _).trans room))
    rw [card] at drop retain
    change level m+1≤level n at drop
    change log (log (n:ℝ))-(level n)^β ≤ log (log (m:ℝ))-(level m)^β at retain
    exact ⟨m,⟨hm,hrm,by linarith⟩,drop⟩
  apply density_rate hb.1 hb.2 (C := C)
  intro n hn hr
  by_contra! large
  obtain ⟨m,⟨hm,hrm,room⟩,small⟩ := descend step n (show good n from ⟨hn,hr,large.le⟩)
  have ml : (1:ℝ) < m := by exact_mod_cast hm
  have ll : (1:ℝ) < l := by exact_mod_cast (show 1 < l by dsimp [l]; omega)
  have poslevel : 0≤level m := (by norm_num : (0:ℝ)≤2).trans (le_max_left _ _)
  have low : log (log (l:ℝ)) ≤ log (log (m:ℝ)) :=
    (le_max_right _ _).trans ((le_add_of_nonneg_left (rpow_nonneg poslevel β)).trans room)
  have lm := (log_le_log_iff (by linarith : (0:ℝ) < l) (by linarith : (0:ℝ) < m)).mp
    ((log_le_log_iff (log_pos ll) (log_pos ml)).mp low)
  exact (not_lt_of_ge small) (terminal m ((le_max_right 2 limit).trans (by exact_mod_cast lm)) hrm)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1
