import OMAStatements.S_oeis_a264925
import Mathlib
import Mathlib.RingTheory.PowerSeries.Expand

open OMA.S_oeis_a264925

namespace OMA.S_oeis_a264925.Proof

/-- Partitions of `n` using only parts from a finite set `S` with positive weights `w`. -/
private structure SupportedPart {α : Type*} (S : Finset α) (w : α → ℕ) (n : ℕ) where
  parts : Multiset α
  mem_S : ∀ x ∈ parts, x ∈ S
  sum_w : (parts.map w).sum = n

private lemma SupportedPart.ext' {α : Type*} {S : Finset α} {w : α → ℕ} {n : ℕ}
    {P Q : SupportedPart S w n} (h : P.parts = Q.parts) : P = Q := by
  cases P; cases Q; simp only [SupportedPart.mk.injEq]; exact h

private lemma finite_supportedPart {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℕ)
    (hw : ∀ x ∈ S, 1 ≤ w x) (n : ℕ) : Finite (SupportedPart S w n) := by
  have hinj : Function.Injective (fun (P : SupportedPart S w n) (x : ↥S) =>
      (⟨P.parts.count x.1, Nat.lt_succ_of_le (by
        have hle : Multiset.replicate (P.parts.count x.1) x.1 ≤ P.parts :=
          Multiset.le_count_iff_replicate_le.mp le_rfl
        have hadd := congrArg (fun M => (M.map w).sum) (Multiset.sub_add_cancel hle)
        rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
          smul_eq_mul, P.sum_w] at hadd
        have hwx := hw x.1 x.2
        have hmul : P.parts.count x.1 ≤ P.parts.count x.1 * w x.1 := Nat.le_mul_of_pos_right _ hwx
        omega)⟩ : Fin (n + 1))) := by
    intro P Q h
    apply SupportedPart.ext'
    rw [Multiset.ext]
    intro a
    by_cases ha : a ∈ S
    · exact congrArg Fin.val (congrFun h ⟨a, ha⟩)
    · have hP : P.parts.count a = 0 := Multiset.count_eq_zero.mpr fun hm => ha (P.mem_S a hm)
      have hQ : Q.parts.count a = 0 := Multiset.count_eq_zero.mpr fun hm => ha (Q.mem_S a hm)
      rw [hP, hQ]
  exact Finite.of_injective _ hinj

private noncomputable def genSeries {α : Type*} (S : Finset α) (w : α → ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.card (SupportedPart S w n) : ℤ)

private lemma one_sub_X_pow_mul_geom (d : ℕ) (hd : 1 ≤ d) :
    (1 - PowerSeries.X ^ d : PowerSeries ℤ) *
      PowerSeries.mk (fun n => if d ∣ n then (1 : ℤ) else 0) = 1 := by
  have h : PowerSeries.expand d (by omega) (PowerSeries.mk 1 : PowerSeries ℤ) =
      PowerSeries.mk (fun n => if d ∣ n then (1 : ℤ) else 0) := by
    ext n
    simp [PowerSeries.coeff_expand]
  simpa only [map_mul, map_sub, map_one, h,
    PowerSeries.expand_X (R := ℤ) d (by omega), mul_comm] using
    congrArg (PowerSeries.expand d (by omega)) (PowerSeries.mk_one_mul_one_sub_eq_one ℤ)

private lemma euler_prod_genSeries {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℕ)
    (hw : ∀ x ∈ S, 1 ≤ w x) :
    (∏ x ∈ S, (1 - PowerSeries.X ^ w x : PowerSeries ℤ)) * genSeries S w = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    ext n
    unfold genSeries
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero =>
      have : Unique (SupportedPart (∅ : Finset α) w 0) :=
        { default := ⟨0, fun _ h => absurd h (Multiset.notMem_zero _), rfl⟩
          uniq := fun P => by
            apply SupportedPart.ext'
            ext a
            simp only [Multiset.count_zero]
            exact Multiset.count_eq_zero.mpr fun hm => Finset.notMem_empty a (P.mem_S a hm) }
      simp
    | succ m =>
      have : IsEmpty (SupportedPart (∅ : Finset α) w (m + 1)) :=
        ⟨fun P => by
          have hp0 : P.parts = 0 := by
            ext a
            simp only [Multiset.count_zero]
            exact Multiset.count_eq_zero.mpr fun hm => Finset.notMem_empty a (P.mem_S a hm)
          have hs := P.sum_w
          rw [hp0, Multiset.map_zero, Multiset.sum_zero] at hs
          omega⟩
      simp
  | @insert a S ha ih =>
    have hw_a : 1 ≤ w a := hw a (Finset.mem_insert_self a S)
    have hw_S : ∀ x ∈ S, 1 ≤ w x := fun x hx => hw x (Finset.mem_insert_of_mem hx)
    have hgen_ins : genSeries (insert a S) w =
        PowerSeries.mk (fun n => if w a ∣ n then (1 : ℤ) else 0) * genSeries S w := by
      ext n
      unfold genSeries
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      have hterm : ∀ p : ℕ × ℕ,
          PowerSeries.coeff p.1 (PowerSeries.mk (fun m => if w a ∣ m then (1 : ℤ) else 0)) *
          PowerSeries.coeff p.2 (PowerSeries.mk fun m => (Nat.card (SupportedPart S w m) : ℤ)) =
          if w a ∣ p.1 then (Nat.card (SupportedPart S w p.2) : ℤ) else 0 := by
        intro p
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        split_ifs <;> simp
      simp_rw [hterm]
      -- Equivalence: SupportedPart (insert a S) w n ≃ Σ k : Fin (n / w a + 1), SupportedPart S w (n - k * w a)
      let e : SupportedPart (insert a S) w n ≃
          Σ k : Fin (n / w a + 1), SupportedPart S w (n - k.1 * w a) :=
        { toFun := fun P =>
            let k := P.parts.count a
            have hle : Multiset.replicate k a ≤ P.parts :=
              Multiset.le_count_iff_replicate_le.mp le_rfl
            have hadd := congrArg (fun M => (M.map w).sum) (Multiset.sub_add_cancel hle)
            have hsum_sub : ((P.parts - Multiset.replicate k a).map w).sum + k * w a = n := by
              simpa [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
                Multiset.sum_replicate, smul_eq_mul, P.sum_w] using hadd
            have hk_le : k ≤ n / w a :=
              (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            ⟨⟨k, Nat.lt_succ_of_le hk_le⟩,
              ⟨P.parts - Multiset.replicate k a,
                fun x hx => by
                  have hxP : x ∈ P.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
                  have hxa : x ≠ a := by
                    intro hxa; subst hxa
                    have h0 : (P.parts - Multiset.replicate k x).count x = 0 := by
                      rw [Multiset.count_sub, Multiset.count_replicate_self]; omega
                    exact absurd (Multiset.count_pos.mpr hx) (by omega)
                  rcases Finset.mem_insert.mp (P.mem_S x hxP) with rfl | hxS
                  · exact absurd rfl hxa
                  · exact hxS,
                by dsimp only; omega⟩⟩
          invFun := fun ⟨k, Q⟩ =>
            have hk_mul : k.1 * w a ≤ n :=
              (Nat.le_div_iff_mul_le (by omega)).mp (Nat.lt_succ_iff.mp k.2)
            ⟨Q.parts + Multiset.replicate k.1 a,
              fun x hx => by
                rcases Multiset.mem_add.mp hx with hxQ | hxR
                · exact Finset.mem_insert_of_mem (Q.mem_S x hxQ)
                · rw [Multiset.eq_of_mem_replicate hxR]; exact Finset.mem_insert_self a S,
              by
                rw [Multiset.map_add, Multiset.sum_add, Q.sum_w, Multiset.map_replicate,
                  Multiset.sum_replicate, smul_eq_mul]
                omega⟩
          left_inv := fun P => by
            apply SupportedPart.ext'
            dsimp only
            have hle : Multiset.replicate (P.parts.count a) a ≤ P.parts :=
              Multiset.le_count_iff_replicate_le.mp le_rfl
            exact Multiset.sub_add_cancel hle
          right_inv := fun ⟨k, Q⟩ => by
            dsimp only
            have hcnt : (Q.parts + Multiset.replicate k.1 a).count a = k.1 := by
              rw [Multiset.count_add, Multiset.count_replicate_self,
                Multiset.count_eq_zero.mpr (fun hm => ha (Q.mem_S a hm)), zero_add]
            refine Sigma.ext (Fin.ext hcnt) ?_
            have hparts_eq : (Q.parts + Multiset.replicate k.1 a) -
                Multiset.replicate ((Q.parts + Multiset.replicate k.1 a).count a) a = Q.parts := by
              rw [hcnt]
              exact Multiset.add_sub_cancel_right
            have hQ : ∀ (k' : Fin (n / w a + 1)) (hk' : k' = k)
                (Q' : SupportedPart S w (n - k'.1 * w a)),
                Q'.parts = Q.parts → HEq Q' Q := by
              rintro _ rfl Q' hQp
              exact heq_of_eq (SupportedPart.ext' hQp)
            exact hQ _ (Fin.ext hcnt) _ hparts_eq }
      have : ∀ k : Fin (n / w a + 1), Finite (SupportedPart S w (n - k.1 * w a)) :=
        fun k => finite_supportedPart S w hw_S (n - k.1 * w a)
      have hcard_nat : Nat.card (SupportedPart (insert a S) w n) =
          ∑ k ∈ Finset.range (n / w a + 1), Nat.card (SupportedPart S w (n - k * w a)) := by
        rw [Nat.card_congr e, Nat.card_sigma]
        rw [Fin.sum_univ_eq_sum_range (fun k => Nat.card (SupportedPart S w (n - k * w a)))]
      have hcard_Z : (Nat.card (SupportedPart (insert a S) w n) : ℤ) =
          ∑ k ∈ Finset.range (n / w a + 1), (Nat.card (SupportedPart S w (n - k * w a)) : ℤ) := by
        exact_mod_cast hcard_nat
      rw [hcard_Z]
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun p _ => p.1 / w a) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter] at hp
        have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp.1
        simp only [Finset.mem_range]
        have : p.1 / w a ≤ n / w a := Nat.div_le_div_right (by omega)
        omega
      · intro p₁ hp₁ p₂ hp₂ hdiv
        simp only [Finset.mem_filter] at hp₁ hp₂
        have hsum1 : p₁.1 + p₁.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₁.1
        have hsum2 : p₂.1 + p₂.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₂.1
        have h1 : p₁.1 = w a * (p₁.1 / w a) := (Nat.mul_div_cancel' hp₁.2).symm
        have h2 : p₂.1 = w a * (p₂.1 / w a) := (Nat.mul_div_cancel' hp₂.2).symm
        have hp1 : p₁.1 = p₂.1 := by rw [h1, h2, hdiv]
        exact Prod.ext hp1 (by omega)
      · intro k hk
        simp only [Finset.mem_range] at hk
        have hkn : k * w a ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
        refine ⟨(k * w a, n - k * w a), ?_, ?_⟩
        · simp only [Finset.mem_filter]
          exact ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), dvd_mul_left (w a) k⟩
        · exact Nat.mul_div_cancel k (by omega)
      · intro p hp
        simp only [Finset.mem_filter] at hp
        have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp.1
        have h1 : p.1 / w a * w a = p.1 := Nat.div_mul_cancel hp.2
        have h2 : p.2 = n - p.1 / w a * w a := by omega
        rw [h2]
    rw [Finset.prod_insert ha, hgen_ins]
    calc (1 - PowerSeries.X ^ w a) * (∏ x ∈ S, (1 - PowerSeries.X ^ w x)) *
            (PowerSeries.mk (fun n => if w a ∣ n then (1 : ℤ) else 0) * genSeries S w)
        = ((1 - PowerSeries.X ^ w a) * PowerSeries.mk (fun n => if w a ∣ n then (1 : ℤ) else 0)) *
            ((∏ x ∈ S, (1 - PowerSeries.X ^ w x)) * genSeries S w) := by ring
      _ = 1 * 1 := by rw [one_sub_X_pow_mul_geom (w a) hw_a, ih hw_S]
      _ = 1 := mul_one 1

/-- Number of positive `d`-tuples summing to `m` equals `Nat.choose (m - 1) (d - 1)`. -/
private lemma card_pos_tuples :
    ∀ (d m : ℕ), 1 ≤ d →
      ((Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 m)).filter
        (fun c : Fin d → ℕ => ∑ i : Fin d, c i = m)).card =
      if m < d then 0 else Nat.choose (m - 1) (d - 1) := by
  intro d
  induction d with
  | zero => intro _ hd; omega
  | succ r ih =>
    intro m _
    cases r with
    | zero =>
      -- d = 1
      by_cases hm : m < 1
      · have hm0 : m = 0 := by omega
        subst hm0; simp
      · rw [if_neg hm, Nat.sub_self, Nat.choose_zero_right]
        have hsing : ((Fintype.piFinset (fun _ : Fin 1 => Finset.Icc 1 m)).filter
            (fun c : Fin 1 → ℕ => ∑ i : Fin 1, c i = m)) = {fun _ => m} := by
          ext c
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton,
            Fin.sum_univ_one]
          constructor
          · rintro ⟨_, hsum⟩; ext i; fin_cases i; exact hsum
          · rintro rfl
            refine ⟨fun _ => ⟨?_, le_rfl⟩, rfl⟩
            dsimp only
            omega
        rw [hsing, Finset.card_singleton]
    | succ q =>
      -- d = q + 2
      set S := (Fintype.piFinset (fun _ : Fin (q + 2) => Finset.Icc 1 m)).filter
        (fun c : Fin (q + 2) → ℕ => ∑ i : Fin (q + 2), c i = m)
      by_cases hm : m < q + 2
      · rw [if_pos hm]
        have hemp : S = ∅ := by
          ext c
          simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
            Finset.notMem_empty, iff_false]
          rintro ⟨hc, hsum⟩
          have hge : q + 2 ≤ ∑ i : Fin (q + 2), c i := by
            calc q + 2 = ∑ _i : Fin (q + 2), (1 : ℕ) := by simp
              _ ≤ ∑ i : Fin (q + 2), c i := Finset.sum_le_sum fun i _ => (hc i).1
          omega
        rw [hemp, Finset.card_empty]
      · rw [if_neg hm]
        -- Partition S by the value of c 0 ∈ Finset.Icc 1 (m - (q + 1))
        have hfib : S.card = ∑ a ∈ Finset.Icc 1 (m - (q + 1)),
            (S.filter (fun c => c 0 = a)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext c
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · intro hc
              have hc' := Finset.mem_filter.mp hc
              have hpos := Fintype.mem_piFinset.mp hc'.1
              have htail : q + 1 ≤ ∑ i : Fin (q + 1), c i.succ := by
                calc q + 1 = ∑ _i : Fin (q + 1), (1 : ℕ) := by simp
                  _ ≤ ∑ i : Fin (q + 1), c i.succ :=
                    Finset.sum_le_sum fun i _ => (Finset.mem_Icc.mp (hpos i.succ)).1
              have hsum := hc'.2
              rw [Fin.sum_univ_succ] at hsum
              exact ⟨c 0, ⟨(Finset.mem_Icc.mp (hpos 0)).1, by omega⟩, hc, rfl⟩
            · rintro ⟨a, _, hc, _⟩; exact hc
          · intro a₁ _ a₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro c h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hfib]
        have hfiber_card : ∀ a ∈ Finset.Icc 1 (m - (q + 1)),
            (S.filter (fun c => c 0 = a)).card = Nat.choose (m - a - 1) q := by
          intro a ha
          simp only [Finset.mem_Icc] at ha
          have hih := ih (m - a) (by omega)
          have hnotlt : ¬ (m - a < q + 1) := by omega
          rw [if_neg hnotlt, show q + 1 - 1 = q by omega] at hih
          rw [← hih]
          refine Finset.card_nbij'
            (fun c => fun i : Fin (q + 1) => c i.succ)
            (fun c' => Fin.cons a c') ?_ ?_ ?_ ?_
          · intro c hc
            simp only [Finset.mem_coe, S, Finset.mem_filter, Fintype.mem_piFinset,
              Finset.mem_Icc] at hc ⊢
            have hsum := hc.1.2
            rw [Fin.sum_univ_succ, hc.2] at hsum
            refine ⟨fun i => ⟨(hc.1.1 i.succ).1, ?_⟩, by omega⟩
            have hle : c i.succ ≤ ∑ j : Fin (q + 1), c j.succ :=
              Finset.single_le_sum (f := fun j : Fin (q + 1) => c j.succ)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          · intro c' hc'
            simp only [Finset.mem_coe, S, Finset.mem_filter, Fintype.mem_piFinset,
              Finset.mem_Icc] at hc' ⊢
            refine ⟨⟨fun i => ?_, ?_⟩, rfl⟩
            · refine Fin.cases ?_ ?_ i
              · simp only [Fin.cons_zero]; omega
              · intro j; simp only [Fin.cons_succ]; have := hc'.1 j; omega
            · rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              omega
          · intro c hc
            simp only [Finset.mem_coe, Finset.mem_filter] at hc
            ext i
            refine Fin.cases ?_ ?_ i
            · simp only [Fin.cons_zero, hc.2]
            · intro j; simp only [Fin.cons_succ]
          · intro c' _
            ext j; simp only [Fin.cons_succ]
        rw [Finset.sum_congr rfl hfiber_card]
        -- Hockey-stick identity: ∑_{a=1..m-(q+1)} C(m - a - 1, q) = C(m - 1, q + 1)
        have hshift : (∑ a ∈ Finset.Icc 1 (m - (q + 1)), Nat.choose (m - a - 1) q) =
            ∑ k ∈ Finset.range (m - 1), Nat.choose k q := by
          have hsub : (∑ k ∈ Finset.range (m - 1), Nat.choose k q) =
              ∑ k ∈ Finset.Ico q (m - 1), Nat.choose k q := by
            symm
            refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) ?_
            intro k hk hnot
            simp only [Finset.mem_range] at hk
            simp only [Finset.mem_Ico] at hnot
            exact Nat.choose_eq_zero_of_lt (by omega)
          rw [hsub]
          refine Finset.sum_bij (fun a _ => m - a - 1) ?_ ?_ ?_ ?_
          · intro a ha; simp only [Finset.mem_Icc] at ha; simp only [Finset.mem_Ico]; omega
          · intro a₁ h₁ a₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
          · intro k hk; simp only [Finset.mem_Ico] at hk
            exact ⟨m - 1 - k, by simp [Finset.mem_Icc]; omega, by omega⟩
          · intro _ _; rfl
        rw [hshift, show q + 2 - 1 = q + 1 by omega]
        exact Nat.sum_range_add_choose (m - 1) q |>.symm |> fun _ => by
          have hhs : ∀ N : ℕ, ∑ k ∈ Finset.range N, Nat.choose k q = Nat.choose N (q + 1) := by
            intro N
            induction N with
            | zero => simp
            | succ t iht =>
              rw [Finset.sum_range_succ, iht, Nat.choose_succ_succ, add_comm]
          exact hhs (m - 1)

private lemma binomExp_eq_choose (k : ℕ) :
    binomExp k = Nat.choose (k + 4) 4 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [binomExp, Nat.descFactorial_succ, Nat.add_sub_assoc, Nat.factorial]
  congr 1
  ring

private lemma main_proof (n : ℕ) : a n = (Nat.card (FiveColorPartition n) : ℤ) := by
  set M := n + 1
  set S : Finset ColorTuple :=
    (Fintype.piFinset (fun _ : Fin 5 => Finset.Icc 1 (M + 4))).filter
      (fun c => tupleSize c < M + 5)
  have hw_S : ∀ c ∈ S, 1 ≤ tupleSize c := by
    intro c hc
    have hc1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1
    unfold tupleSize
    calc 1 ≤ c 0 := (Finset.mem_Icc.mp (hc1 0)).1
      _ ≤ ∑ i : Fin 5, c i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  have hprod : (∏ c ∈ S, (1 - PowerSeries.X ^ tupleSize c : PowerSeries ℤ)) = denomProd M := by
    unfold denomProd
    have hmaps : ∀ c ∈ S, tupleSize c - 5 ∈ Finset.range M := by
      intro c hc
      have hc1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1
      have hlt := (Finset.mem_filter.mp hc).2
      have hge5 : 5 ≤ tupleSize c := by
        unfold tupleSize
        calc 5 = ∑ _i : Fin 5, (1 : ℕ) := by simp
          _ ≤ ∑ i : Fin 5, c i := Finset.sum_le_sum fun i _ => (Finset.mem_Icc.mp (hc1 i)).1
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hconst : ∀ c ∈ S.filter (fun c => tupleSize c - 5 = k),
        (1 - PowerSeries.X ^ tupleSize c : PowerSeries ℤ) = 1 - PowerSeries.X ^ (k + 5) := by
      intro c hc
      have hcS := (Finset.mem_filter.mp hc).1
      have heq := (Finset.mem_filter.mp hc).2
      have hc1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hcS).1
      have hge5 : 5 ≤ tupleSize c := by
        unfold tupleSize
        calc 5 = ∑ _i : Fin 5, (1 : ℕ) := by simp
          _ ≤ ∑ i : Fin 5, c i := Finset.sum_le_sum fun i _ => (Finset.mem_Icc.mp (hc1 i)).1
      have hsz : tupleSize c = k + 5 := by omega
      rw [hsz]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, binomExp_eq_choose k]
    congr 1
    have hfilt_eq : S.filter (fun c => tupleSize c - 5 = k) =
        (Fintype.piFinset (fun _ : Fin 5 => Finset.Icc 1 (k + 5))).filter
          (fun c : Fin 5 → ℕ => ∑ i : Fin 5, c i = k + 5) := by
      ext c
      rw [Finset.mem_filter]
      dsimp only [S]
      rw [Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
      unfold tupleSize
      constructor
      · rintro ⟨⟨hc1, _⟩, heq⟩
        have hge5 : 5 ≤ ∑ i : Fin 5, c i := by
          calc 5 = ∑ _i : Fin 5, (1 : ℕ) := by simp
            _ ≤ ∑ i : Fin 5, c i := Finset.sum_le_sum fun i _ => (Finset.mem_Icc.mp (hc1 i)).1
        have hsum : ∑ i : Fin 5, c i = k + 5 := by omega
        refine ⟨fun i => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hc1 i)).1, ?_⟩, hsum⟩
        have hle : c i ≤ ∑ j : Fin 5, c j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · rintro ⟨hc1, hsum⟩
        exact ⟨⟨fun i => Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp (hc1 i)).1, by have := (Finset.mem_Icc.mp (hc1 i)).2; omega⟩,
          by omega⟩, by omega⟩
    rw [hfilt_eq]
    have hcard := card_pos_tuples 5 (k + 5) (by decide)
    have hnotlt : ¬ (k + 5 < 5) := by omega
    rw [if_neg hnotlt, show k + 5 - 1 = k + 4 by omega, show 5 - 1 = 4 by decide] at hcard
    exact hcard
  have heuler := euler_prod_genSeries S tupleSize hw_S
  rw [hprod] at heuler
  have hinv : Ring.inverse (denomProd M) = genSeries S tupleSize := by
    have hunit : IsUnit (denomProd M) :=
      ⟨⟨denomProd M, genSeries S tupleSize, heuler, by rw [mul_comm, heuler]⟩, rfl⟩
    have h1 : denomProd M * Ring.inverse (denomProd M) = 1 := Ring.mul_inverse_cancel _ hunit
    calc Ring.inverse (denomProd M)
        = 1 * Ring.inverse (denomProd M) := (one_mul _).symm
      _ = (genSeries S tupleSize * denomProd M) * Ring.inverse (denomProd M) := by
          rw [mul_comm (genSeries S tupleSize), heuler]
      _ = genSeries S tupleSize * (denomProd M * Ring.inverse (denomProd M)) := mul_assoc _ _ _
      _ = genSeries S tupleSize * 1 := by rw [h1]
      _ = genSeries S tupleSize := mul_one _
  unfold a
  change PowerSeries.coeff n (Ring.inverse (denomProd M)) = (Nat.card (FiveColorPartition n) : ℤ)
  rw [hinv, genSeries, PowerSeries.coeff_mk]
  congr 1
  -- Equivalence between SupportedPart S tupleSize n and FiveColorPartition n
  have e : SupportedPart S tupleSize n ≃ FiveColorPartition n :=
    { toFun := fun P =>
        ⟨P.parts,
          fun c hc => fun i =>
            (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (P.mem_S c hc)).1 i)).1,
          P.sum_w⟩
      invFun := fun P =>
        ⟨P.parts,
          fun c hc => by
            have hle_sum : tupleSize c ≤ n := by
              rw [← P.parts_sum]
              exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem tupleSize hc)
            simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
            refine ⟨fun i => ⟨P.parts_pos c hc i, ?_⟩, by omega⟩
            have hci : c i ≤ tupleSize c :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega,
          P.parts_sum⟩
      left_inv := fun P => by cases P; rfl
      right_inv := fun P => by cases P; rfl }
  exact Nat.card_congr e

end OMA.S_oeis_a264925.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a264925.main :=
  OMA.S_oeis_a264925.Proof.main_proof
