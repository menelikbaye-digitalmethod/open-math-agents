import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1

/-!
# The 61-present, 73-absent branch for the repeated prime 19

If the exponent of 2 is at least 64, this branch requires 127 or 151.
When they are both present, a direct product comparison places the next
simple prime at or above 2037. The first hypothesis retains the complement.

The frontier algorithm is due to @aroth01. @cristian-frunze used it for
the repeated prime 17. The prime-19 setup and frontier argument are adapted
from @ChristFollower873461's commit dedede4c26725525c52b1345f4db75d3aaf9700a.
@arssshi treated the 61-absent and the 61-and-73 branches in PR 90788 and
desk note 361592. @KeyJayY recorded a broader partial computation in note 389220.
-/
namespace NineteenSupport

theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow
  zleaf_form zleaf_bound)

namespace Sieve

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem subProdsLe_step :
  let subProdsLe (N : ℕ) : List ℕ → List ℕ :=
    List.rec [1] (fun c _ acc => acc ++ (acc.map (fun d => c*d)).filter (fun d => decide (d ≤ N)))
  ∀ (N c : ℕ) (t : List ℕ), subProdsLe N (c::t) = subProdsLe N t ++ ((subProdsLe N t).map (fun d => c*d)).filter (fun d => decide (d ≤ N)) := by
  intro subProdsLe N c t
  exact rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem memB_step :
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  ∀ (v x : ℕ) (t : List ℕ), memB v (x::t) = (Nat.beq v x || memB v t) := by
  intro memB v x t
  exact rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem minOpt_step :
  let minOpt : List ℕ → Option ℕ :=
    List.rec none (fun v _ acc => match acc with | none => some v | some u => some (min v u))
  ∀ (v : ℕ) (t : List ℕ), minOpt (v::t) = (match minOpt t with | none => some v | some u => some (min v u)) := by
  intro minOpt v t
  exact rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem firstLive_step :
  let trialDivisors := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 71, 73, 83, 97, 139, 167, 181, 317] : List ℕ)
  let comp (v : ℕ) : Bool :=
    trialDivisors.any (fun q => v % q == 0 && Nat.blt q v)
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  let dead (X Y : List ℕ) (v : ℕ) : Bool :=
    v == 0 || comp v || memB v X || memB v Y
  let minOpt : List ℕ → Option ℕ :=
    List.rec none (fun v _ acc => match acc with | none => some v | some u => some (min v u))
  let firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ) :=
    Nat.rec (fun _ => none) (fun _ acc l => match minOpt l with
      | none => none
      | some v => if dead X Y v then acc (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v)))
  ∀ (X Y : List ℕ) (f : ℕ) (l : List ℕ), firstLive X Y (f+1) l = (match minOpt l with | none => none | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v))) := by
  intro trialDivisors comp memB dead minOpt firstLive X Y f l
  exact rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem incl :
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  ∀ {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X), St P (y :: X) Y N := by
  intro St P X Y N y h hy hyX
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem excl :
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  ∀ {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P), St P X (y :: Y) N := by
  intro St P X Y N y h hy
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem mem_subProdsLe :
  let subProdsLe (N : ℕ) : List ℕ → List ℕ :=
    List.rec [1] (fun c _ acc => acc ++ (acc.map (fun d => c*d)).filter (fun d => decide (d ≤ N)))
  ∀ (N : ℕ), ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l := by
  intro subProdsLe
  have subProdsLe_step : ∀ (N c : ℕ) (t : List ℕ), subProdsLe N (c::t) = subProdsLe N t ++ ((subProdsLe N t).map (fun d => c*d)).filter (fun d => decide (d ≤ N)) := @Sieve.subProdsLe_step
  intro N
  let rec recurse_mem_subProdsLe : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
    | [], _, d, hd, _ => by
      rw [List.prod_nil, Nat.dvd_one] at hd
      rw [hd]
      exact List.mem_singleton.mpr rfl
    | c :: t, hl, d, hd, hdN => by
      have hc : c.Prime := hl c List.mem_cons_self
      have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      rw [List.prod_cons] at hd
      rw [subProdsLe_step]
      rw [List.mem_append, List.mem_filter, List.mem_map]
      by_cases hcd : c ∣ d
      · obtain ⟨d', rfl⟩ := hcd
        have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
        exact Or.inr ⟨⟨d', recurse_mem_subProdsLe t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
          decide_eq_true hdN⟩
      · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
        rw [mul_comm] at hd
        exact Or.inl (recurse_mem_subProdsLe t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)
  exact recurse_mem_subProdsLe

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem not_comp :
  let trialDivisors := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 71, 73, 83, 97, 139, 167, 181, 317] : List ℕ)
  let comp (v : ℕ) : Bool :=
    trialDivisors.any (fun q => v % q == 0 && Nat.blt q v)
  ∀ {p : ℕ} (hp : p.Prime) (_ : p ≠ 2), comp p = false := by
  intro trialDivisors comp p hp h_unused
  have hsm : ∀ q ∈ trialDivisors, 1 < q := by decide
  unfold comp
  rw [List.any_eq_false]
  intro q hq hc
  rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
  have hq1 : 1 < q := hsm q hq
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem minOpt_none :
  let minOpt : List ℕ → Option ℕ :=
    List.rec none (fun v _ acc => match acc with | none => some v | some u => some (min v u))
  ∀ l : List ℕ, minOpt l = none → l = [] := by
  intro minOpt
  have minOpt_step : ∀ (v : ℕ) (t : List ℕ), minOpt (v::t) = (match minOpt t with | none => some v | some u => some (min v u)) := @Sieve.minOpt_step
  let rec recurse_minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
    | [], _ => rfl
    | v :: t, h => by
      rw [minOpt_step] at h
      split at h <;> exact absurd h (by simp)
  exact recurse_minOpt_none

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem minOpt_some :
  let minOpt : List ℕ → Option ℕ :=
    List.rec none (fun v _ acc => match acc with | none => some v | some u => some (min v u))
  ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v := by
  intro minOpt
  have minOpt_step : ∀ (v : ℕ) (t : List ℕ), minOpt (v::t) = (match minOpt t with | none => some v | some u => some (min v u)) := @Sieve.minOpt_step
  have minOpt_none : ∀ l : List ℕ, minOpt l = none → l = [] := @Sieve.minOpt_none
  let rec recurse_minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
    | [], y, h => by simp [minOpt] at h
    | v :: t, y, h => by
      rw [minOpt_step] at h
      split at h
      · rename_i hn
        have ht := minOpt_none t hn
        rw [Option.some.injEq] at h
        subst h
        subst ht
        exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
      · rename_i u hu
        obtain ⟨hut, hmin⟩ := recurse_minOpt_some t u hu
        rw [Option.some.injEq] at h
        subst h
        refine ⟨?_, fun w hw => ?_⟩
        · rcases Nat.le_total v u with hvu | huv
          · rw [Nat.min_eq_left hvu]
            exact List.mem_cons_self
          · rw [Nat.min_eq_right huv]
            exact List.mem_cons_of_mem _ hut
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact Nat.min_le_left _ _
          · exact (Nat.min_le_right _ _).trans (hmin w hw)
  exact recurse_minOpt_some

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem memB_iff :
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  ∀ (v : ℕ), ∀ l : List ℕ, memB v l = true ↔ v ∈ l := by
  intro memB
  have memB_step : ∀ (v x : ℕ) (t : List ℕ), memB v (x::t) = (Nat.beq v x || memB v t) := @Sieve.memB_step
  intro v
  let rec recurse_memB_iff : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
    | [] => by simp [memB]
    | x :: t => by
      rw [memB_step]
      rw [Bool.or_eq_true, recurse_memB_iff t, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Nat.eq_of_beq_eq_true h)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl (h ▸ Nat.beq_refl v)
        · exact Or.inr h
  exact recurse_memB_iff

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem dead_cons :
  let trialDivisors := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 71, 73, 83, 97, 139, 167, 181, 317] : List ℕ)
  let comp (v : ℕ) : Bool :=
    trialDivisors.any (fun q => v % q == 0 && Nat.blt q v)
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  let dead (X Y : List ℕ) (v : ℕ) : Bool :=
    v == 0 || comp v || memB v X || memB v Y
  ∀ {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false), dead X Y v = false ∧ v ≠ y := by
  intro trialDivisors comp memB dead
  have memB_iff : ∀ (v : ℕ), ∀ l : List ℕ, memB v l = true ↔ v ∈ l := @Sieve.memB_iff
  intro X Y y v h
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem firstLive_some :
  let trialDivisors := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 71, 73, 83, 97, 139, 167, 181, 317] : List ℕ)
  let comp (v : ℕ) : Bool :=
    trialDivisors.any (fun q => v % q == 0 && Nat.blt q v)
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  let dead (X Y : List ℕ) (v : ℕ) : Bool :=
    v == 0 || comp v || memB v X || memB v Y
  let minOpt : List ℕ → Option ℕ :=
    List.rec none (fun v _ acc => match acc with | none => some v | some u => some (min v u))
  let firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ) :=
    Nat.rec (fun _ => none) (fun _ acc l => match minOpt l with
      | none => none
      | some v => if dead X Y v then acc (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v)))
  ∀ (X Y : List ℕ), ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l := by
  intro trialDivisors comp memB dead minOpt firstLive
  have firstLive_step : ∀ (X Y : List ℕ) (f : ℕ) (l : List ℕ), firstLive X Y (f+1) l = (match minOpt l with | none => none | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v))) := @Sieve.firstLive_step
  have minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v := @Sieve.minOpt_some
  intro X Y
  let rec recurse_firstLive_some : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
    | 0, _, _, _, h => by simp [firstLive] at h
    | f + 1, l, y, r, h => by
      rw [firstLive_step] at h
      split at h
      · exact absurd h (by simp)
      · rename_i v hv
        obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
        split_ifs at h with hd
        · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := recurse_firstLive_some f _ y r h
          have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
            rw [bne_iff_ne]
            rintro rfl
            rw [hd] at hwd
            exact absurd hwd (by simp)
          exact ⟨(List.mem_filter.mp hy).1, hyd,
            fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
            fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
            fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
        · rw [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
            fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
            fun w hw => (List.mem_filter.mp hw).1⟩
  exact recurse_firstLive_some

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem firstLive_none :
  let trialDivisors := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 71, 73, 83, 97, 139, 167, 181, 317] : List ℕ)
  let comp (v : ℕ) : Bool :=
    trialDivisors.any (fun q => v % q == 0 && Nat.blt q v)
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  let dead (X Y : List ℕ) (v : ℕ) : Bool :=
    v == 0 || comp v || memB v X || memB v Y
  let minOpt : List ℕ → Option ℕ :=
    List.rec none (fun v _ acc => match acc with | none => some v | some u => some (min v u))
  let firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ) :=
    Nat.rec (fun _ => none) (fun _ acc l => match minOpt l with
      | none => none
      | some v => if dead X Y v then acc (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v)))
  ∀ (X Y : List ℕ), ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true := by
  intro trialDivisors comp memB dead minOpt firstLive
  have firstLive_step : ∀ (X Y : List ℕ) (f : ℕ) (l : List ℕ), firstLive X Y (f+1) l = (match minOpt l with | none => none | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v))) := @Sieve.firstLive_step
  have minOpt_none : ∀ l : List ℕ, minOpt l = none → l = [] := @Sieve.minOpt_none
  have minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v := @Sieve.minOpt_some
  intro X Y
  let rec recurse_firstLive_none : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
    | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
    | f + 1, l, hf, h => by
      rw [firstLive_step] at h
      split at h
      · rename_i hn
        rw [minOpt_none l hn]
        intro v hv
        exact absurd hv List.not_mem_nil
      · rename_i v hv
        obtain ⟨hvl, -⟩ := minOpt_some l v hv
        split_ifs at h with hd
        · have hlen : (l.filter (fun u => u != v)).length < l.length :=
            List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
          have ih := recurse_firstLive_none f _ (by omega) h
          intro w hw
          by_cases hwv : w = v
          · rw [hwv]
            exact hd
          · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)
  exact recurse_firstLive_none

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem dvd_of_primes :
  ∀ {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d) (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D), d ∣ D := by
  intro d D hsq h
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem mem_opens :
  let opens (X : List ℕ) : List ℕ :=
    X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))
  ∀ {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h5 : c ≠ 5) (h : ∀ x ∈ X, ¬ c ∣ x + 1), c ∈ opens X := by
  intro opens X c hc h5 h
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h5, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem opens_cons :
  let opens (X : List ℕ) : List ℕ :=
    X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))
  let opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
    (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
      O.filter (fun c => (y + 1) % c != 0)
  ∀ (y : ℕ) (X : List ℕ), opens (y :: X) = opensCons y X (opens X) := by
  intro opens opensCons y X
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 5 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 5 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem succProd_eq :
  let succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod
  ∀ {X : List ℕ} (hn : X.Nodup), ∏ x ∈ X.toFinset, (x + 1) = succProd X := by
  intro succProd X hn
  exact List.prod_toFinset _ hn

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem prod_eq :
  ∀ {X : List ℕ} (hn : X.Nodup), ∏ x ∈ X.toFinset, x = X.prod := by
  intro X hn
  rw [List.prod_toFinset _ hn, List.map_id']

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pow_window :
  ∀ {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N), 2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  intro N w i t hw hwN ht h1 h2
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cand_mem :
  let subProdsLe (N : ℕ) : List ℕ → List ℕ :=
    List.rec [1] (fun c _ acc => acc ++ (acc.map (fun d => c*d)).filter (fun d => decide (d ≤ N)))
  let trialDivisors := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 71, 73, 83, 97, 139, 167, 181, 317] : List ℕ)
  let comp (v : ℕ) : Bool :=
    trialDivisors.any (fun q => v % q == 0 && Nat.blt q v)
  let opens (X : List ℕ) : List ℕ :=
    X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))
  let candsA (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
    (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
      (subProdsLe (N / z ^ j) O).map (fun d =>
        2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))
  let cands (z : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA z (opens X) N
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  let dead (X Y : List ℕ) (v : ℕ) : Bool :=
    v == 0 || comp v || memB v X || memB v Y
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N) {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X), p ∈ cands z X N ∧ dead X Y p = false := by
  intro subProdsLe trialDivisors comp opens candsA cands memB dead Ctx St
  have mem_subProdsLe : ∀ (N : ℕ), ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l := @Sieve.mem_subProdsLe
  have not_comp : ∀ {p : ℕ} (hp : p.Prime) (_ : p ≠ 2), comp p = false := @Sieve.not_comp
  have memB_iff : ∀ (v : ℕ), ∀ l : List ℕ, memB v l = true ↔ v ∈ l := @Sieve.memB_iff
  have dvd_of_primes : ∀ {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d) (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D), d ∣ D := @Sieve.dvd_of_primes
  have mem_opens : ∀ {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h5 : c ≠ 5) (h : ∀ x ∈ X, ¬ c ∣ x + 1), c ∈ opens X := @Sieve.mem_opens
  have pow_window : ∀ {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N), 2 ^ (Nat.log2 (N / w) + 1) * w = t := @Sieve.pow_window
  intro z m K K' P C X Y N h p hp hpN hpN' hpX
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.2.2.1 p hp).1
  have hp2 := (C.2.2.1 p hp).2
  have hz1 : z ≠ 1 := by
    have := C.2.1
    omega
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 z hz1
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * z ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ z := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.2.2.2.2.2.2.2.1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.2.2.2.2.2.2.2.2.2.2.1 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.2.2.2.2.2.2.2.2.1 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.2.2.2.2.2.2.2.2.2.1 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : z ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < z ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (z ^ j * d) := by rw [hiu, hjd]
  have hwN : z ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (z ^ j * d) ≤ 2 ^ i * (z ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < z ^ j := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0, zero_mul] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hw0
    exact absurd hw0 (lt_irrefl 0))
  have hzjN : z ^ j ≤ N := (Nat.le_mul_of_pos_right _ hd0).trans hwN
  have hjlt : j < Nat.log2 N + 2 := by
    have h1 : 2 ^ j ≤ z ^ j := Nat.pow_le_pow_left (by have := C.2.1; omega) j
    have h2 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    by_contra hge
    have h3 : 2 ^ (Nat.log2 N + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    rw [pow_succ] at h3
    omega
  have hmem : d ∈ subProdsLe (N / z ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.2.2.1 c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [Nat.ble_eq]
    exact hzjN
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem extend :
  let subProdsLe (N : ℕ) : List ℕ → List ℕ :=
    List.rec [1] (fun c _ acc => acc ++ (acc.map (fun d => c*d)).filter (fun d => decide (d ≤ N)))
  let trialDivisors := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 71, 73, 83, 97, 139, 167, 181, 317] : List ℕ)
  let comp (v : ℕ) : Bool :=
    trialDivisors.any (fun q => v % q == 0 && Nat.blt q v)
  let opens (X : List ℕ) : List ℕ :=
    X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))
  let candsA (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
    (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
      (subProdsLe (N / z ^ j) O).map (fun d =>
        2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))
  let cands (z : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA z (opens X) N
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  let dead (X Y : List ℕ) (v : ℕ) : Bool :=
    v == 0 || comp v || memB v X || memB v Y
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N N' : ℕ} (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands z X N, dead X Y v = false → N' ≤ v), St P X Y N' := by
  intro subProdsLe trialDivisors comp opens candsA cands memB dead Ctx St
  have cand_mem : ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N) {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X), p ∈ cands z X N ∧ dead X Y p = false := @Sieve.cand_mem
  intro z m K K' P C X Y N N' h hN' hchk
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem up_kill :
  let succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod
  let upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S
  let upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N) (hchk : upOk X = true), False := by
  intro succProd upOkA upOk Ctx St
  have succProd_eq : ∀ {X : List ℕ} (hn : X.Nodup), ∏ x ∈ X.toFinset, (x + 1) = succProd X := @Sieve.succProd_eq
  have prod_eq : ∀ {X : List ℕ} (hn : X.Nodup), ∏ x ∈ X.toFinset, x = X.prod := @Sieve.prod_eq
  intro z m K K' P C X Y N h hchk
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.2.2.2.1
  rw [← h1, ← h2] at E
  have hK' : 0 < K' := lt_of_lt_of_le C.2.2.2.2.1 C.2.2.2.2.2.1
  have key : 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * (K * ((∏ p ∈ P \ X.toFinset, p) * (2 * X.prod))) := by ring
      _ ≤ 2 ^ m * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul C.2.2.2.2.2.1 (Nat.mul_le_mul hQ hchk))
      _ < (2 ^ m + 1) * (K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' (Nat.mul_pos hpos hSpos))
      _ = (2 ^ m + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem balance_q :
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K'), (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  intro Ctx z m K K' P C
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.2.2.1 p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C.2.2.2.2.1
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.2.2.2.1
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem weight_list :
  let succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod
  ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ) := by
  intro succProd
  let rec recurse_weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
    | [], _ => by simp [succProd]
    | x :: t, h => by
      have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
      have ht : (0 : ℚ) < (t.prod : ℚ) := by
        exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
      have ih := recurse_weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
      unfold succProd at ih ⊢
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
      push_cast
      field_simp
  exact recurse_weight_list

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem zfib :
  ∀ {z N : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N), ∀ (J i : ℕ) (L : Finset ℕ), 1 ≤ i →
    (∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) → (∀ q ∈ L, N ≤ q) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((z : ℚ) ^ (i + J) / ((z : ℚ) ^ (i + J) - 3)) := by
  intro z N hz hN
  let rec recurse_zfib : ∀ (J i : ℕ) (L : Finset ℕ), 1 ≤ i →
    (∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) → (∀ q ∈ L, N ≤ q) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((z : ℚ) ^ (i + J) / ((z : ℚ) ^ (i + J) - 3))
    | 0, i, L, hi, hL, _ => by
      rw [pow_zero, one_mul, add_zero]
      exact zleaf_bound hz i hi L hL
    | J + 1, i, L, hi, hL, hLN => by
      classical
      have hN5 : (5 : ℚ) ≤ N := by exact_mod_cast hN
      have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
      have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i)
        (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
      have h1 : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
          ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
        refine tail_bound _ _ N rfl (by omega) (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
          (fun q hq q' hq' hlt => ?_)
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
        obtain ⟨k', hk'⟩ := (Finset.mem_filter.mp hq').2
        have hzi : 0 < z ^ i := Nat.pos_of_ne_zero (by positivity)
        have hkk : k < k' := by
          by_contra hge
          have := Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
          omega
        have h3 : 2 ^ (k + 1) * z ^ i ≤ 2 ^ k' * z ^ i :=
          Nat.mul_le_mul_right (z ^ i) (Nat.pow_le_pow_right (by norm_num : 0 < 2) hkk)
        have e : 2 ^ (k + 1) * z ^ i = 2 * (2 ^ k * z ^ i) := by ring
        omega
      have h2 := recurse_zfib J (i + 1) (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i)) (by omega)
        (fun q hq => by
          obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
          obtain ⟨k, j, hk, hj, hkj⟩ := hL q hqL
          refine ⟨k, j, hk, ?_, hkj⟩
          by_contra hlt
          have hji : j = i := by omega
          exact hne ⟨k, hji ▸ hkj⟩)
        (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
      have h0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) := Finset.prod_nonneg fun q hq => by
        have : (5 : ℚ) ≤ q := by exact_mod_cast hN.trans (hLN q (Finset.mem_filter.mp hq).1)
        exact div_nonneg (by linarith) (by linarith)
      rw [← hsplit]
      calc (∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * z ^ i), (((q : ℚ) + 1) / ((q : ℚ) - 1))
          ≤ (((N : ℚ) + 1) / ((N : ℚ) - 3)) * ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J *
              ((z : ℚ) ^ (i + 1 + J) / ((z : ℚ) ^ (i + 1 + J) - 3))) := mul_le_mul h1 h2 h0 hT0
        _ = (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (i + (J + 1)) / ((z : ℚ) ^ (i + (J + 1)) - 3)) := by
            rw [pow_succ, show i + 1 + J = i + (J + 1) by ring]
            ring
  exact recurse_zfib

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem final_ineq :
  ∀ {z S Pi N E J : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) (hPi : 0 < Pi) (h : (2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (E + (J + 1)) * z ^ (J + 1) <
      2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ E * (N - 3) ^ (J + 1) * (z ^ (J + 1) - 3)), (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) < 2 := by
  intro z S Pi N E J hz hN hPi h
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have hz3 : 3 < z ^ (J + 1) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
  obtain ⟨w, hw⟩ : ∃ w, z ^ (J + 1) = w + 3 := ⟨z ^ (J + 1) - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  have ew : w + 3 - 3 = w := by omega
  rw [e1, e3, hw, ew] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hwq : (0 : ℚ) < w := by exact_mod_cast (by omega : 0 < w)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hzq : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have hwz : ((z : ℚ)) ^ (J + 1) = w + 3 := by exact_mod_cast hw
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) ^ (J + 1) *
        ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) =
      (((2 : ℚ) ^ 64 + 1) * ((z : ℚ) ^ 32 + 1) * S * ((k : ℚ) + 3 + 1) ^ (E + (J + 1)) * ((w : ℚ) + 3)) /
        (2 ^ 64 * (z : ℚ) ^ 32 * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ) ^ (J + 1) * w) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    have e6 : (w : ℚ) + 3 - 3 = w := by ring
    rw [hwz, e4, e5, e6, div_pow, div_pow, pow_add]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem low_kill :
  let opens (X : List ℕ) : List ℕ :=
    X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))
  let succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod
  let jOf (z N : ℕ) : ℕ := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length
  let lowOkA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
    Nat.ble 5 N &&
      Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
        (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))
  let lowOk (z : ℕ) (X : List ℕ) (N : ℕ) : Bool := lowOkA z (opens X) (succProd X) X.prod N
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N) (hchk : lowOk z X N = true), False := by
  intro opens succProd jOf lowOkA lowOk Ctx St
  have mem_opens : ∀ {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h5 : c ≠ 5) (h : ∀ x ∈ X, ¬ c ∣ x + 1), c ∈ opens X := @Sieve.mem_opens
  have balance_q : ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K'), (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := @Sieve.balance_q
  have weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ) := @Sieve.weight_list
  have zfib : ∀ {z N : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N), ∀ (J i : ℕ) (L : Finset ℕ), 1 ≤ i →
    (∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) → (∀ q ∈ L, N ≤ q) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ J * ((z : ℚ) ^ (i + J) / ((z : ℚ) ^ (i + J) - 3)) := @Sieve.zfib
  have final_ineq : ∀ {z S Pi N E J : ℕ} (hz : 4 ≤ z) (hN : 5 ≤ N) (hPi : 0 < Pi) (h : (2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (E + (J + 1)) * z ^ (J + 1) <
      2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ E * (N - 3) ^ (J + 1) * (z ^ (J + 1) - 3)), (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (J + 1) * ((z : ℚ) ^ (J + 1) / ((z : ℚ) ^ (J + 1) - 3))) < 2 := @Sieve.final_ineq
  intro z m K K' P C X Y N h hchk
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  have hz4 : 4 ≤ z := by
    have := C.2.1
    omega
  have hz2 : z ≠ 2 := by
    have := C.2.1
    omega
  classical
  obtain ⟨g, hg⟩ := exists_child ({z} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({z} : Finset ℕ) → c ≠ z := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ z ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.2.2.2.2.2.2.2.1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.2.2.1 p hp).1 (C.2.2.1 p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.2.2.1 _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.2.2.1 q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.2.2.2.2.2.2.2.2.1 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.2.2.1 q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.2.2.2.2.2.2.2.2.2.2.1 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.2.2.2.2.2.2.2.2.1 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.2.2.1 q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.2.2.2.2.2.2.2.2.1 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)

  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ jOf z N * ((z : ℚ) ^ (1 + jOf z N) / ((z : ℚ) ^ (1 + jOf z N) - 3)) := by
    refine zfib hz4 hN5 (jOf z N) 1 _ le_rfl (fun q hq => ?_)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
    have hqP := hRP q hqR
    refine zleaf_form C.1 hz2 (C.2.2.1 q hqP).1 (C.2.2.1 q hqP).2 ((hg q).2.1 (not_not.mp hg1')) ?_
    rintro ⟨k, hk⟩
    rw [hk] at hzq
    have := (Nat.prime_dvd_prime_iff_eq C.1 Nat.prime_two).mp (C.1.dvd_of_dvd_pow hzq)
    exact hz2 this
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => z ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hz3 : (3 : ℚ) < (z : ℚ) ^ (1 + jOf z N) := by
    have h1 : 3 < z ^ (1 + jOf z N) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) z)
    exact_mod_cast h1
  have hZ0 : (0 : ℚ) ≤ (z : ℚ) ^ (1 + jOf z N) / ((z : ℚ) ^ (1 + jOf z N) - 3) :=
    div_nonneg (by linarith) (by linarith)
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    rw [← hsplit1, ← hsplit2]
    have hBC : (∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => z ∣ q + 1),
          (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ z ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)) := by
      have h := mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (mul_nonneg (pow_nonneg hT0 _) hZ0)
      refine le_trans h (le_of_eq ?_)
      rw [pow_succ, add_comm 1 (jOf z N)]
      ring
    exact mul_le_mul hprodA hBC
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.2.2.1 x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hz4 hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.2.2.2.2.2.2.2.2.2.2.2)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hzq : (0 : ℚ) < (z : ℚ) := by exact_mod_cast (by omega : 0 < z)
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
          ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) :=
      mul_le_mul (by linarith) C.2.2.2.2.2.2.1 hKq0 (by positivity)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
          ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
            ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3)))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
            ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ (jOf z N + 1) *
              ((z : ℚ) ^ (jOf z N + 1) / ((z : ℚ) ^ (jOf z N + 1) - 3))))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  have hbal' : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem search_step :
  let subProdsLe (N : ℕ) : List ℕ → List ℕ :=
    List.rec [1] (fun c _ acc => acc ++ (acc.map (fun d => c*d)).filter (fun d => decide (d ≤ N)))
  let trialDivisors := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 71, 73, 83, 97, 139, 167, 181, 317] : List ℕ)
  let comp (v : ℕ) : Bool :=
    trialDivisors.any (fun q => v % q == 0 && Nat.blt q v)
  let opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
    (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
      O.filter (fun c => (y + 1) % c != 0)
  let candsA (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
    (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
      (subProdsLe (N / z ^ j) O).map (fun d =>
        2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  let dead (X Y : List ℕ) (v : ℕ) : Bool :=
    v == 0 || comp v || memB v X || memB v Y
  let minOpt : List ℕ → Option ℕ :=
    List.rec none (fun v _ acc => match acc with | none => some v | some u => some (min v u))
  let firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ) :=
    Nat.rec (fun _ => none) (fun _ acc l => match minOpt l with
      | none => none
      | some v => if dead X Y v then acc (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v)))
  let upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S
  let jOf (z N : ℕ) : ℕ := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length
  let lowOkA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
    Nat.ble 5 N &&
      Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
        (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))
  let search (z : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) :
      ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool :=
    Nat.rec (fun _ _ _ _ _ _ _ => false) (fun _ acc X Y N O S Pi l =>
      upOkA Pi S || lowOkA z O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
        match firstLive X Y (l.length + 1) l with
        | none => acc X Y (2*N-1) O S Pi (candsA z O (2*N-1))
        | some (y,r) => acc (y::X) Y y (opensCons y X O) ((y+1)*S) (y*Pi) (candsA z (opensCons y X O) y) &&
          acc X (y::Y) N O S Pi r)
  ∀ (z : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ), search z holes (f+1) X Y N O S Pi l =
    (upOkA Pi S || lowOkA z O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length+1) l with
      | none => search z holes f X Y (2*N-1) O S Pi (candsA z O (2*N-1))
      | some (y,r) => search z holes f (y::X) Y y (opensCons y X O) ((y+1)*S) (y*Pi) (candsA z (opensCons y X O) y) &&
        search z holes f X (y::Y) N O S Pi r) := by
  intro subProdsLe trialDivisors comp opensCons candsA memB dead minOpt firstLive upOkA jOf lowOkA search z holes f X Y N O S Pi l
  exact rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem sound :
  let subProdsLe (N : ℕ) : List ℕ → List ℕ :=
    List.rec [1] (fun c _ acc => acc ++ (acc.map (fun d => c*d)).filter (fun d => decide (d ≤ N)))
  let trialDivisors := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 71, 73, 83, 97, 139, 167, 181, 317] : List ℕ)
  let comp (v : ℕ) : Bool :=
    trialDivisors.any (fun q => v % q == 0 && Nat.blt q v)
  let opens (X : List ℕ) : List ℕ :=
    X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))
  let opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
    (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
      O.filter (fun c => (y + 1) % c != 0)
  let succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod
  let candsA (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
    (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
      (subProdsLe (N / z ^ j) O).map (fun d =>
        2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))
  let cands (z : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA z (opens X) N
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  let dead (X Y : List ℕ) (v : ℕ) : Bool :=
    v == 0 || comp v || memB v X || memB v Y
  let minOpt : List ℕ → Option ℕ :=
    List.rec none (fun v _ acc => match acc with | none => some v | some u => some (min v u))
  let firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ) :=
    Nat.rec (fun _ => none) (fun _ acc l => match minOpt l with
      | none => none
      | some v => if dead X Y v then acc (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v)))
  let upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S
  let jOf (z N : ℕ) : ℕ := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length
  let lowOkA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
    Nat.ble 5 N &&
      Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
        (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  let search (z : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) :
      ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool :=
    Nat.rec (fun _ _ _ _ _ _ _ => false) (fun _ acc X Y N O S Pi l =>
      upOkA Pi S || lowOkA z O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
        match firstLive X Y (l.length + 1) l with
        | none => acc X Y (2*N-1) O S Pi (candsA z O (2*N-1))
        | some (y,r) => acc (y::X) Y y (opensCons y X O) ((y+1)*S) (y*Pi) (candsA z (opensCons y X O) y) &&
          acc X (y::Y) N O S Pi r)
  ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') (holes : List (List ℕ × List ℕ × ℕ)) (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False), ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands z X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands z X N) →
      search z holes f X Y N O S Pi l = true → St P X Y N → False := by
  intro subProdsLe trialDivisors comp opens opensCons succProd candsA cands memB dead minOpt firstLive upOkA jOf lowOkA Ctx St search
  let upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)
  let lowOk (z : ℕ) (X : List ℕ) (N : ℕ) : Bool := lowOkA z (opens X) (succProd X) X.prod N
  have incl : ∀ {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X), St P (y :: X) Y N := @Sieve.incl
  have excl : ∀ {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P), St P X (y :: Y) N := @Sieve.excl
  have memB_iff : ∀ (v : ℕ), ∀ l : List ℕ, memB v l = true ↔ v ∈ l := @Sieve.memB_iff
  have dead_cons : ∀ {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false), dead X Y v = false ∧ v ≠ y := @Sieve.dead_cons
  have firstLive_some : ∀ (X Y : List ℕ), ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l := @Sieve.firstLive_some
  have firstLive_none : ∀ (X Y : List ℕ), ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true := @Sieve.firstLive_none
  have opens_cons : ∀ (y : ℕ) (X : List ℕ), opens (y :: X) = opensCons y X (opens X) := @Sieve.opens_cons
  have extend : ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N N' : ℕ} (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands z X N, dead X Y v = false → N' ≤ v), St P X Y N' := @Sieve.extend
  have up_kill : ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N) (hchk : upOk X = true), False := @Sieve.up_kill
  have low_kill : ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N) (hchk : lowOk z X N = true), False := @Sieve.low_kill
  have search_step : ∀ (z : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ), search z holes (f+1) X Y N O S Pi l =
    (upOkA Pi S || lowOkA z O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length+1) l with
      | none => search z holes f X Y (2*N-1) O S Pi (candsA z O (2*N-1))
      | some (y,r) => search z holes f (y::X) Y y (opensCons y X O) ((y+1)*S) (y*Pi) (candsA z (opensCons y X O) y) &&
        search z holes f X (y::Y) N O S Pi r) := @Sieve.search_step
  intro z m K K' P C holes hh
  let rec recurse_sound : ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands z X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands z X N) →
      search z holes f X Y N O S Pi l = true → St P X Y N → False
    | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
    | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
      subst hO hS hPi
      rw [search_step] at h
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h with ((h | h) | h) | h
      · exact up_kill C hs h
      · exact low_kill C hs h
      · rw [List.any_eq_true] at h
        obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
        rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        exact hh _ _ _ hmem hs
      · split at h
        · rename_i hnone
          have hall := firstLive_none X Y (l.length + 1) l (Nat.lt_succ_self _) hnone
          refine recurse_sound f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun _ hv _ => hv)
            (fun _ hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
          rw [hall v (hI v hv hd)] at hd
          exact absurd hd (by simp)
        · rename_i y r hsome
          obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y (l.length + 1) l y r hsome
          have hylt : y + 1 < 2 * N := by
            have hyc := hII y hymem
            unfold cands candsA at hyc
            have := (List.mem_filter.mp hyc).2
            rwa [Nat.blt_eq] at this
          have hyd' := hyd
          unfold dead at hyd'
          rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
          have hyX : y ∉ X := fun hm => by
            rw [(memB_iff y X).mpr hm] at hyd'
            exact absurd hyd'.1.2 (by simp)
          rw [Bool.and_eq_true] at h
          have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
          have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
          by_cases hy : y ∈ P
          · have hl : candsA z (opensCons y X (opens X)) y = cands z (y :: X) y := by
              unfold cands
              rw [opens_cons]
            exact recurse_sound f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
              (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
          · exact recurse_sound f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
              (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
              (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)
  exact recurse_sound

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem chunk_sound :
  let subProdsLe (N : ℕ) : List ℕ → List ℕ :=
    List.rec [1] (fun c _ acc => acc ++ (acc.map (fun d => c*d)).filter (fun d => decide (d ≤ N)))
  let trialDivisors := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 71, 73, 83, 97, 139, 167, 181, 317] : List ℕ)
  let comp (v : ℕ) : Bool :=
    trialDivisors.any (fun q => v % q == 0 && Nat.blt q v)
  let opens (X : List ℕ) : List ℕ :=
    X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))
  let opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
    (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
      O.filter (fun c => (y + 1) % c != 0)
  let succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod
  let candsA (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
    (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
      (subProdsLe (N / z ^ j) O).map (fun d =>
        2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))
  let cands (z : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA z (opens X) N
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  let dead (X Y : List ℕ) (v : ℕ) : Bool :=
    v == 0 || comp v || memB v X || memB v Y
  let minOpt : List ℕ → Option ℕ :=
    List.rec none (fun v _ acc => match acc with | none => some v | some u => some (min v u))
  let firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ) :=
    Nat.rec (fun _ => none) (fun _ acc l => match minOpt l with
      | none => none
      | some v => if dead X Y v then acc (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v)))
  let upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S
  let jOf (z N : ℕ) : ℕ := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length
  let lowOkA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
    Nat.ble 5 N &&
      Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
        (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  let search (z : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) :
      ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool :=
    Nat.rec (fun _ _ _ _ _ _ _ => false) (fun _ acc X Y N O S Pi l =>
      upOkA Pi S || lowOkA z O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
        match firstLive X Y (l.length + 1) l with
        | none => acc X Y (2*N-1) O S Pi (candsA z O (2*N-1))
        | some (y,r) => acc (y::X) Y y (opensCons y X O) ((y+1)*S) (y*Pi) (candsA z (opensCons y X O) y) &&
          acc X (y::Y) N O S Pi r)
  ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') (holes : List (List ℕ × List ℕ × ℕ)) (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N) (h : search z holes f X Y N (opens X) (succProd X) X.prod (cands z X N) = true), St P X Y N → False := by
  intro subProdsLe trialDivisors comp opens opensCons succProd candsA cands memB dead minOpt firstLive upOkA jOf lowOkA Ctx St search
  have sound : ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') (holes : List (List ℕ × List ℕ × ℕ)) (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False), ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands z X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands z X N) →
      search z holes f X Y N O S Pi l = true → St P X Y N → False := @Sieve.sound
  intro z m K K' P C holes hh f X Y N hN h
  exact sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun _ hv _ => hv) (fun _ hv => hv) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem setupH :
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  ∀ {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz7 : 7 ≤ z) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (he : n.factorization z % 32 = 0) (ha : padicValNat 2 n % 4 = 2) (hm : 64 ≤ padicValNat 2 n) (Y : List ℕ) (hY : ∀ y ∈ Y, y = z ∨ ¬ y ∣ n), ∃ (P : Finset ℕ) (m K K' : ℕ), Ctx z P m K K' ∧ St P [3, 5] Y 3 ∧ (∀ q ∈ P, q ∣ n) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ n → q ∈ P := by
  intro Ctx St n z h hz hz7 hS he ha hm Y hY
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz2 : z ≠ 2 := by omega
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hzP : z ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self z)
  have hYP : ∀ y ∈ Y, y ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := by
    intro y hy hmem
    rcases hY y hy with rfl | hnd
    · exact hzP hmem
    · exact hnd (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1))
  have hPn : ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), q ∣ n :=
    fun q hq => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  have hnP : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ n →
      q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    fun q hq hq2 hqz hqn => Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, h.2.ne'⟩⟩,
        fun hmem => hqz (Finset.mem_singleton.mp hmem)⟩
  have he32 : 32 ≤ n.factorization z := by
    have hpos := hz.factorization_pos_of_dvd h.2.ne' hzn
    omega
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) = P at hP E hzP hYP hPn hnP
  generalize padicValNat 2 n = m at E ha hm
  generalize n.factorization z = e at E he32
  have hnz : ∀ {c : ℕ}, c ≠ z → c ∉ ({z} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one ha
  have h5P := S2 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m
  have h3P := S1 3 (by norm_num) (by norm_num) (hnz (by omega)) 5 h5P (by norm_num)
  have hzq : (7 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz7
  have hpow : (z : ℚ) ^ 32 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he32
  have hp32 : (0 : ℚ) < (z : ℚ) ^ 32 := by positivity
  have hpe : (0 : ℚ) < (z : ℚ) ^ e := by positivity
  refine ⟨P, m, z ^ e, 1 + z ^ e,
    ⟨hz,
      by omega,
      hP,
      E,
      Nat.pos_of_ne_zero (by positivity),
      Nat.le_add_left _ _,
      by
        push_cast
        rw [div_le_div_iff₀ hpe hp32]
        nlinarith [hpow],
      fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hnz hcz) p hp hd,
      fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hnz hcz) p hp p' hp' hd hd',
      fun c hc hc2 hcz p hp => S6 c hc hc2 (hnz hcz) p hp,
      S4 5 (by norm_num) (by norm_num) (hnz (by omega)) h5m,
      hm⟩,
    ⟨fun x hx => ?_, by decide, hYP, fun p hp hp3 => ?_⟩, hPn, hnP⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem none_refuted :
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  let Refuted (P : Finset ℕ) (s : List ℕ × List ℕ × ℕ) : Prop :=
    St P s.1 s.2.1 s.2.2 → False
  ∀ {P : Finset ℕ}, ∀ s ∈ ([] : List (List ℕ × List ℕ × ℕ)), Refuted P s := by
  intro St Refuted P
  simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem add_refuted :
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  let Refuted (P : Finset ℕ) (s : List ℕ × List ℕ × ℕ) : Prop :=
    St P s.1 s.2.1 s.2.2 → False
  ∀ {P : Finset ℕ} {s : List ℕ × List ℕ × ℕ} {ss : List (List ℕ × List ℕ × ℕ)} (h : Refuted P s) (hs : ∀ t ∈ ss, Refuted P t), ∀ t ∈ s :: ss, Refuted P t := by
  intro St Refuted P s ss h hs
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs _ ht

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem check_block :
  let subProdsLe (N : ℕ) : List ℕ → List ℕ :=
    List.rec [1] (fun c _ acc => acc ++ (acc.map (fun d => c*d)).filter (fun d => decide (d ≤ N)))
  let trialDivisors := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 71, 73, 83, 97, 139, 167, 181, 317] : List ℕ)
  let comp (v : ℕ) : Bool :=
    trialDivisors.any (fun q => v % q == 0 && Nat.blt q v)
  let opens (X : List ℕ) : List ℕ :=
    X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))
  let opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
    (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
      O.filter (fun c => (y + 1) % c != 0)
  let succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod
  let candsA (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
    (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
      (subProdsLe (N / z ^ j) O).map (fun d =>
        2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))
  let cands (z : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA z (opens X) N
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  let dead (X Y : List ℕ) (v : ℕ) : Bool :=
    v == 0 || comp v || memB v X || memB v Y
  let minOpt : List ℕ → Option ℕ :=
    List.rec none (fun v _ acc => match acc with | none => some v | some u => some (min v u))
  let firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ) :=
    Nat.rec (fun _ => none) (fun _ acc l => match minOpt l with
      | none => none
      | some v => if dead X Y v then acc (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v)))
  let upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S
  let jOf (z N : ℕ) : ℕ := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length
  let lowOkA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
    Nat.ble 5 N &&
      Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
        (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  let search (z : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) :
      ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool :=
    Nat.rec (fun _ _ _ _ _ _ _ => false) (fun _ acc X Y N O S Pi l =>
      upOkA Pi S || lowOkA z O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
        match firstLive X Y (l.length + 1) l with
        | none => acc X Y (2*N-1) O S Pi (candsA z O (2*N-1))
        | some (y,r) => acc (y::X) Y y (opensCons y X O) ((y+1)*S) (y*Pi) (candsA z (opensCons y X O) y) &&
          acc X (y::Y) N O S Pi r)
  let Refuted (P : Finset ℕ) (s : List ℕ × List ℕ × ℕ) : Prop :=
    St P s.1 s.2.1 s.2.2 → False
  ∀ {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 19 P m K K') (s : List ℕ × List ℕ × ℕ) (hs : List (List ℕ × List ℕ × ℕ)) (closed : ∀ t ∈ hs, Refuted P t) (f : ℕ) (hN : 1 ≤ s.2.2) (h : search 19 hs f s.1 s.2.1 s.2.2 (opens s.1) (succProd s.1)
      s.1.prod (cands 19 s.1 s.2.2) = true), Refuted P s := by
  intro subProdsLe trialDivisors comp opens opensCons succProd candsA cands memB dead minOpt firstLive upOkA jOf lowOkA Ctx St search Refuted
  have chunk_sound : ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') (holes : List (List ℕ × List ℕ × ℕ)) (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N) (h : search z holes f X Y N (opens X) (succProd X) X.prod (cands z X N) = true), St P X Y N → False := @Sieve.chunk_sound
  intro P m K K' C s hs closed f hN h
  exact chunk_sound C hs (fun X Y N ht => closed (X,Y,N) ht) f s.1 s.2.1 s.2.2 hN h

private theorem closedNil {Pred : (List ℕ × List ℕ × ℕ) → Prop} :
    ∀ t ∈ ([] : List (List ℕ × List ℕ × ℕ)), Pred t := by simp

private theorem closedCons {Pred : (List ℕ × List ℕ × ℕ) → Prop} {s : List ℕ × List ℕ × ℕ}
    {ss : List (List ℕ × List ℕ × ℕ)} (h : Pred s) (hs : ∀ t ∈ ss, Pred t) :
    ∀ t ∈ s :: ss, Pred t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs _ ht

section Certificates
variable {Pred : (List ℕ × List ℕ × ℕ) → Prop}
variable (advance :
  let subProdsLe (N : ℕ) : List ℕ → List ℕ :=
    List.rec [1] (fun c _ acc => acc ++ (acc.map (fun d => c*d)).filter (fun d => decide (d ≤ N)))
  let trialDivisors := ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 71, 73, 83, 97, 139, 167, 181, 317] : List ℕ)
  let comp (v : ℕ) : Bool :=
    trialDivisors.any (fun q => v % q == 0 && Nat.blt q v)
  let opens (X : List ℕ) : List ℕ :=
    X.filter (fun c => c != 5 && X.all (fun x => (x + 1) % c != 0))
  let opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
    (if y != 5 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
      O.filter (fun c => (y + 1) % c != 0)
  let succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod
  let candsA (z : ℕ) (O : List ℕ) (N : ℕ) : List ℕ :=
    (((List.range (Nat.log2 N + 2)).filter (fun j => Nat.ble (z ^ j) N)).flatMap (fun j =>
      (subProdsLe (N / z ^ j) O).map (fun d =>
        2 ^ (Nat.log2 (N / (z ^ j * d)) + 1) * (z ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))
  let cands (z : ℕ) (X : List ℕ) (N : ℕ) : List ℕ := candsA z (opens X) N
  let memB (v : ℕ) : List ℕ → Bool :=
    List.rec false (fun x _ acc => Nat.beq v x || acc)
  let dead (X Y : List ℕ) (v : ℕ) : Bool :=
    v == 0 || comp v || memB v X || memB v Y
  let minOpt : List ℕ → Option ℕ :=
    List.rec none (fun v _ acc => match acc with | none => some v | some u => some (min v u))
  let firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ) :=
    Nat.rec (fun _ => none) (fun _ acc l => match minOpt l with
      | none => none
      | some v => if dead X Y v then acc (l.filter (fun u => u != v)) else some (v, l.filter (fun u => u != v)))
  let upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S
  let jOf (z N : ℕ) : ℕ := ((List.range (Nat.log2 N + 1)).filter (fun j => Nat.ble (z ^ (j + 1)) N)).length
  let lowOkA (z : ℕ) (O : List ℕ) (S Pi N : ℕ) : Bool :=
    Nat.ble 5 N &&
      Nat.blt ((2 ^ 64 + 1) * (z ^ 32 + 1) * S * (N + 1) ^ (O.length + (jOf z N + 1)) * z ^ (jOf z N + 1))
        (2 * 2 ^ 64 * z ^ 32 * Pi * (N - 1) ^ O.length * (N - 3) ^ (jOf z N + 1) * (z ^ (jOf z N + 1) - 3))
  let search (z : ℕ) (holes : List (List ℕ × List ℕ × ℕ)) :
      ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool :=
    Nat.rec (fun _ _ _ _ _ _ _ => false) (fun _ acc X Y N O S Pi l =>
      upOkA Pi S || lowOkA z O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
        match firstLive X Y (l.length + 1) l with
        | none => acc X Y (2*N-1) O S Pi (candsA z O (2*N-1))
        | some (y,r) => acc (y::X) Y y (opensCons y X O) ((y+1)*S) (y*Pi) (candsA z (opensCons y X O) y) &&
          acc X (y::Y) N O S Pi r)
  ∀ (s : List ℕ × List ℕ × ℕ) (hs : List (List ℕ × List ℕ × ℕ)), (∀ t ∈ hs, Pred t) →
    ∀ f : ℕ, 1 ≤ s.2.2 →
    search 19 hs f s.1 s.2.1 s.2.2 (opens s.1) (succProd s.1) s.1.prod (cands 19 s.1 s.2.2) = true → Pred s)
include advance

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert_3_0 : Pred ([607, 223, 61, 3, 5, 7, 31, 37], [487, 13, 19, 73, 127, 151], 607) :=
  advance ([607, 223, 61, 3, 5, 7, 31, 37], [487, 13, 19, 73, 127, 151], 607) [] closedNil 10 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert_3_1 : Pred ([223, 61, 3, 5, 7, 31, 37], [13, 19, 73, 127, 151], 223) :=
  advance ([223, 61, 3, 5, 7, 31, 37], [13, 19, 73, 127, 151], 223) [([607, 223, 61, 3, 5, 7, 31, 37], [487, 13, 19, 73, 127, 151], 607)] (closedCons (cert_3_0 advance) closedNil) 11 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert_3_2 : Pred ([61, 3, 5, 7, 31, 37], [13, 19, 73, 127, 151], 61) :=
  advance ([61, 3, 5, 7, 31, 37], [13, 19, 73, 127, 151], 61) [([223, 61, 3, 5, 7, 31, 37], [13, 19, 73, 127, 151], 223)] (closedCons (cert_3_1 advance) closedNil) 13 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem root_3 : Pred ([3, 5, 7, 31, 37], [13, 19, 73, 127, 151], 3) :=
  advance ([3, 5, 7, 31, 37], [13, 19, 73, 127, 151], 3) [([61, 3, 5, 7, 31, 37], [13, 19, 73, 127, 151], 61)] (closedCons (cert_3_2 advance) closedNil) 16 (by decide) (by decide +kernel)

end Certificates

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem search_3 :
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  let Refuted (P : Finset ℕ) (s : List ℕ × List ℕ × ℕ) : Prop :=
    St P s.1 s.2.1 s.2.2 → False
  ∀ {P : Finset ℕ} {m K K' : ℕ} (_C : Ctx 19 P m K K'), Refuted P ([3, 5, 7, 31, 37], [13, 19, 73, 127, 151], 3) := by
  intro Ctx St Refuted P m K K' C
  exact root_3 (Pred := Refuted P) (check_block C)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem no_state :
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  let Refuted (P : Finset ℕ) (s : List ℕ × List ℕ × ℕ) : Prop :=
    St P s.1 s.2.1 s.2.2 → False
  ∀ {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 19 P m K K') {X Y : List ℕ} (incl : ∀ x ∈ X, x ∈ P) (distinct : X.Nodup) (excl : ∀ x ∈ Y, x ∉ P) (cert : Refuted P (X,Y,3)), False := by
  intro Ctx St Refuted
  have incl : ∀ {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X), St P (y :: X) Y N := @Sieve.incl
  have excl : ∀ {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P), St P X (y :: Y) N := @Sieve.excl
  intro P m K K' C X Y incl distinct excl cert
  apply cert
  refine ⟨incl, distinct, excl, ?_⟩
  intro p hp low
  obtain ⟨pr, odd⟩ := C.2.2.1 p hp
  change p < 3 at low
  exact ((Nat.not_lt_of_ge (Nat.lt_of_le_of_ne pr.two_le (Ne.symm odd))) low).elim

private theorem scaledBudget {q D S k T : ℕ}
    (balance : 2 * D = S + k) (upper : T * k ≤ S) (hq : q ≤ T) :
    2 * (q * D) ≤ (q + 1) * S := by
  calc
    2 * (q * D) = q * (2 * D) := Nat.mul_left_comm 2 q D
    _ = q * (S + k) := congrArg (fun b => q * b) balance
    _ = q * S + q * k := Nat.mul_add q S k
    _ ≤ q * S + S := Nat.add_le_add_left ((Nat.mul_le_mul_right k hq).trans upper) _
    _ = (q + 1) * S := (Nat.succ_mul q S).symm

private theorem belowBudget {X : List ℕ} {q D S k T : ℕ}
    (factor : X.prod = D) (shifted : (X.map (fun x => x + 1)).prod = S)
    (balance : 2 * D = S + k) (upper : T * k ≤ S) (hq : q ≤ T) :
    Nat.ble (2 * (q :: X).prod) (((q :: X).map (fun x => x + 1)).prod) = true := by
  change Nat.ble (2 * (q * X.prod)) ((q + 1) * (X.map (fun x => x + 1)).prod) = true
  rw [factor, shifted, Nat.ble_eq]
  exact scaledBudget balance upper hq

private theorem smallForcesExcess (q : ℕ) (hq : q < 2037) :
    Nat.ble (2 * (q :: [3, 5, 7, 31, 37, 61, 127, 151]).prod) (((q :: [3, 5, 7, 31, 37, 61, 127, 151]).map (fun x => x + 1)).prod) = true :=
  belowBudget (D := 140884501695) (S := 281630736384) (k := 138267006) (T := 2036)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Nat.le_of_lt_succ hq)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem next_large :
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  ∀ {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 19 P m K K') (known : ∀ r ∈ ([3, 5, 7, 31, 37, 61, 127, 151] : List ℕ), r ∈ P) {q : ℕ} (pq : q ∈ P) (outside : q ∉ ([3, 5, 7, 31, 37, 61, 127, 151] : List ℕ)), 2037 ≤ q := by
  intro Ctx
  let succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod
  let upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * Pi) S
  let upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  have up_kill : ∀ {z m K K' : ℕ} {P : Finset ℕ} (C : Ctx z P m K K') {X Y : List ℕ} {N : ℕ} (h : St P X Y N) (hchk : upOk X = true), False := @Sieve.up_kill
  intro P m K K' C known q pq outside
  by_contra hsmall
  have valid : St P (q :: [3, 5, 7, 31, 37, 61, 127, 151]) [] 0 := by
    refine ⟨?_, List.nodup_cons.mpr ⟨outside, by decide⟩, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact pq
      · exact known _ hr
    · simp
    · simp
  exact up_kill C valid (smallForcesExcess q (Nat.lt_of_not_ge hsmall))

end Sieve

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem physical {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (hm : 64 ≤ padicValNat 2 n) (ha : padicValNat 2 n % 4 = 2)
    (he : 256 ∣ n.factorization 19) (h7 : 7 ∣ n) (h31 : 31 ∣ n) (h37 : 37 ∣ n) (h13 : ¬ 13 ∣ n)
    (h61 : 61 ∣ n) (h73 : ¬ 73 ∣ n) :
    (127 ∣ n ∨ 151 ∣ n) ∧ (127 ∣ n → 151 ∣ n → ∀ q : ℕ, q.Prime → q ∣ n →
      q ∉ ([2, 19, 3, 5, 7, 31, 37, 61, 127, 151] : List ℕ) → 2037 ≤ q) := by
  let Ctx (z : ℕ) (P : Finset ℕ) (m K K' : ℕ) : Prop :=
      (z.Prime) ∧
      (5 ≤ z) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) ∧
      (0 < K) ∧
      (K ≤ K') ∧
      ((K' : ℚ) / K ≤ ((z : ℚ) ^ 32 + 1) / (z : ℚ) ^ 32) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
      (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧
      (64 ≤ m)
  let St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
    (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X
  let Refuted (P : Finset ℕ) (s : List ℕ × List ℕ × ℕ) : Prop :=
    St P s.1 s.2.1 s.2.2 → False
  have setupH : ∀ {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz7 : 7 ≤ z) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (he : n.factorization z % 32 = 0) (ha : padicValNat 2 n % 4 = 2) (hm : 64 ≤ padicValNat 2 n) (Y : List ℕ) (hY : ∀ y ∈ Y, y = z ∨ ¬ y ∣ n), ∃ (P : Finset ℕ) (m K K' : ℕ), Ctx z P m K K' ∧ St P [3, 5] Y 3 ∧ (∀ q ∈ P, q ∣ n) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ n → q ∈ P := @Sieve.setupH
  have search_3 : ∀ {P : Finset ℕ} {m K K' : ℕ} (_C : Ctx 19 P m K K'), Refuted P ([3, 5, 7, 31, 37], [13, 19, 73, 127, 151], 3) := @Sieve.search_3
  have no_state : ∀ {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 19 P m K K') {X Y : List ℕ} (incl : ∀ x ∈ X, x ∈ P) (distinct : X.Nodup) (excl : ∀ x ∈ Y, x ∉ P) (cert : Refuted P (X,Y,3)), False := @Sieve.no_state
  have next_large : ∀ {P : Finset ℕ} {m K K' : ℕ} (C : Ctx 19 P m K K') (known : ∀ r ∈ ([3, 5, 7, 31, 37, 61, 127, 151] : List ℕ), r ∈ P) {q : ℕ} (pq : q ∈ P) (outside : q ∉ ([3, 5, 7, 31, 37, 61, 127, 151] : List ℕ)), 2037 ≤ q := @Sieve.next_large
  have excluded : ∀ y ∈ ([13, 19] : List ℕ), y = 19 ∨ ¬ y ∣ n := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact Or.inr h13
    · exact Or.inl rfl
  obtain ⟨P, m, K, K', C, S, pn, np⟩ := setupH (z := 19) h (by decide) (by decide) hs (by omega) ha hm
    [13,19] excluded

  have d3 := S.1 3 (by decide)
  have d5 := S.1 5 (by decide)
  have d7 := np 7 (by decide) (by decide) (by decide) h7
  have d31 := np 31 (by decide) (by decide) (by decide) h31
  have d37 := np 37 (by decide) (by decide) (by decide) h37
  have d61 := np 61 (by decide) (by decide) (by decide) h61
  have n13 := S.2.2.1 13 (by decide)
  have n19 := S.2.2.1 19 (by decide)
  have n73 : 73 ∉ P := fun h => h73 (pn 73 h)
  constructor
  · by_cases h127 : 127 ∣ n
    · exact Or.inl h127
    by_cases h151 : 151 ∣ n
    · exact Or.inr h151
    have n127 : 127 ∉ P := fun h => h127 (pn 127 h)
    have n151 : 151 ∉ P := fun h => h151 (pn 151 h)
    exfalso
    refine no_state C (X := [3,5,7,31,37]) (Y := [13,19,73,127,151]) ?_ (by decide) ?_ (search_3 C)
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h127 h151 q hq hqn outside
    have d127 := np 127 (by decide) (by decide) (by decide) h127
    have d151 := np 151 (by decide) (by decide) (by decide) h151
    have q2 : q ≠ 2 := by rintro rfl; exact outside (by decide)
    have q19 : q ≠ 19 := by rintro rfl; exact outside (by decide)
    refine next_large C ?_ (np q hq q2 q19 hqn) ?_
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro hr
      exact outside (List.mem_cons_of_mem 2 (List.mem_cons_of_mem 19 hr))

end NineteenSupport

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1_H2_R2

/-- The branch where 61 is absent or 73 is present. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ 1 + 19 ^ n.factorization 19 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    256 ∣ n.factorization 19 → 31 ∣ n → 37 ∣ n →
    (¬ 61 ∣ n ∨ 73 ∣ n) → padicValNat 2 n ≤ A

/-- The remaining 61-present branch, with its necessary prime and product bounds. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ 1 + 19 ^ n.factorization 19 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    256 ∣ n.factorization 19 → 31 ∣ n → 37 ∣ n →
    61 ∣ n → ¬ 73 ∣ n → (127 ∣ n ∨ 151 ∣ n) →
    (127 ∣ n → 151 ∣ n → ∀ q : ℕ, q.Prime → q ∣ n →
      q ∉ ([2, 19, 3, 5, 7, 31, 37, 61, 127, 151] : List ℕ) → 2037 ≤ q) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1.H2 := by
  rintro ⟨A, f⟩ ⟨B, g⟩
  refine ⟨max 63 (max A B), ?_⟩
  intro n h hs a20 a28 a4 no3 d3 d5 d7 no13 e d31 d37
  by_cases ha : 64 ≤ padicValNat 2 n
  · have ca := f n h hs a20 a28 a4 no3 d3 d5 d7 no13 e d31 d37
    have cb := g n h hs a20 a28 a4 no3 d3 d5 d7 no13 e d31 d37
    by_cases h61 : 61 ∣ n
    · by_cases h73 : 73 ∣ n
      · exact (ca (Or.inr h73)).trans ((le_max_left A B).trans (le_max_right _ _))
      · obtain ⟨required, bound⟩ := NineteenSupport.physical h hs ha a4 e d7 d31 d37 no13 h61 h73
        exact (cb h61 h73 required bound).trans ((le_max_right A B).trans (le_max_right _ _))
    · exact (ca (Or.inl h61)).trans ((le_max_left A B).trans (le_max_right _ _))
  · exact (show padicValNat 2 n ≤ 63 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H2_R1_H2_R2
