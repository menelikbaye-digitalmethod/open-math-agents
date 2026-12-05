import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1

/-!
Every chain of simple odd primes extends at its upper end to a maximal
chain in the same finite set. Extending preserves every earlier divisibility
hit. The last prime must come from a prime-power component successor of
the unitary divisor product. It can occur only to the first power, and in
only one component. The two frequency bounds below therefore need only
address maximal chains, according to whether that source is binary or odd.
-/

-- Credit: @overhex

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R2

open Finset

private theorem extend_to_top (P : Finset ℕ)
    (rise : ∀ x ∈ P, ∀ y ∈ P, x ∣ y+1 → x < y)
    (f : ℕ → ℕ) (k : ℕ) (mem : ∀ i ≤ k, f i ∈ P)
    (edge : ∀ i < k, f i ∣ f (i+1)+1) :
    ∃ (g : ℕ → ℕ) (m : ℕ), k ≤ m ∧ (∀ i ≤ k, g i = f i) ∧ (∀ i ≤ m, g i ∈ P) ∧
      (∀ i < m, g i ∣ g (i+1)+1) ∧ ∀ y ∈ P, ¬g m ∣ y+1 := by
  classical
  by_cases top : ∀ y ∈ P, ¬f k ∣ y+1
  · exact ⟨f,k,le_rfl, fun _ _ => rfl,mem,edge,top⟩
  push Not at top
  obtain ⟨y,hy,hd⟩ := top
  let h := fun i => if i ≤ k then f i else y
  have hm : ∀ i ≤ k+1, h i ∈ P := by
    intro i _
    by_cases hi : i ≤ k <;> simp [h, hi, mem, hy]
  have he : ∀ i < k+1, h i ∣ h (i+1)+1 := by
    intro i hi
    by_cases il : i < k
    · simpa [h, Nat.le_of_lt il, il] using edge i il
    · obtain rfl : i = k := by omega
      simpa [h] using hd
  obtain ⟨g,m,len,agree,hm',he',top'⟩ := extend_to_top P rise h (k+1) hm he
  refine ⟨g,m,by omega,?_,hm',he',top'⟩
  intro i hi
  simpa [h,hi] using agree i (by omega)
termination_by P.sup id - f k
decreasing_by
  have lt := rise _ (mem k le_rfl) y hy hd
  have cap : y ≤ P.sup id := Finset.le_sup (f := id) hy
  simp only [Nat.not_succ_le_self, ↓reduceIte]
  omega

private theorem endpoint_source {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    {p : ℕ} (mem : p ∈ (n.primeFactors.erase 2).filter (fun t => t ∉ S))
    (top : ∀ y ∈ (n.primeFactors.erase 2).filter (fun t => t ∉ S), ¬p ∣ y+1) :
    ∃ b ∈ insert 2 S, p ∣ b ^ n.factorization b + 1 ∧ ¬p^2 ∣ b ^ n.factorization b + 1 := by
  classical
  obtain ⟨er,ps⟩ := Finset.mem_filter.mp mem
  obtain ⟨p2,pn⟩ := Finset.mem_erase.mp er
  have prime := Nat.prime_of_mem_primeFactors pn
  have prodEq := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have pd : p ∣ ∏ t ∈ n.primeFactors, (1+t^n.factorization t) := by
    rw [prodEq]
    exact (Nat.dvd_of_mem_primeFactors pn).mul_left 2
  obtain ⟨b,bn,bd⟩ := (prime.prime.dvd_finsetProd_iff _).mp pd
  have inCore : b ∈ insert 2 S := by
    by_contra h
    have h2 : b ≠ 2 := fun e => h (by simp [e])
    have bs : b ∉ S := fun t => h (Finset.mem_insert_of_mem t)
    have bp := Nat.prime_of_mem_primeFactors bn
    have lo := bp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors bn)
    have hi : ¬2 ≤ n.factorization b := fun v => bs ((spec b).mpr
      ⟨bp,h2,(bp.pow_dvd_iff_le_factorization hn.2.ne').mpr v⟩)
    rw [show n.factorization b=1 by omega, pow_one, Nat.add_comm] at bd
    exact top b (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,bn⟩,bs⟩) bd
  refine ⟨b,inCore,by simpa [Nat.add_comm] using bd,?_⟩
  intro sq
  have hd := Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) bn
  rw [prodEq,Nat.add_comm 1] at hd
  have cop := (prime.coprime_iff_not_dvd.mpr (fun d => p2
    ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d))).pow_left 2
  exact ps ((spec p).mpr ⟨prime,p2,cop.dvd_of_dvd_mul_left (sq.trans hd)⟩)

private theorem unique_source {n p b c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (p2 : p ≠ 2) (simple : ¬p^2 ∣ n)
    (hb : b ∈ n.primeFactors) (hc : c ∈ n.primeFactors)
    (db : p ∣ b ^ n.factorization b + 1) (dc : p ∣ c ^ n.factorization c + 1) : b = c := by
  classical
  by_contra ne
  let F := fun x : ℕ => 1+x^n.factorization x
  have er : c ∈ n.primeFactors.erase b := Finset.mem_erase.mpr ⟨Ne.symm ne,hc⟩
  have d1 : p ∣ F b := by simpa [F, Nat.add_comm] using db
  have d2 : p ∣ F c := by simpa [F, Nat.add_comm] using dc
  have d := Nat.mul_dvd_mul d1 (d2.trans (Finset.dvd_prod_of_mem F er))
  rw [Finset.mul_prod_erase _ _ hb] at d
  change p*p ∣ ∏ x ∈ n.primeFactors, (1+x^n.factorization x) at d
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, ← pow_two] at d
  have cop := (pp.coprime_iff_not_dvd.mpr (fun h => p2
    ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))).pow_left 2
  exact simple (cop.dvd_of_dvd_mul_left d)

def H1 : Prop :=
  ∀ q B W : ℕ, ∃ D : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) →(∀ i < k, f i ∣ f (i+1)+1) →
    (∀ y ∈ P, ¬f k ∣ y+1) →
    (f k ∣ 2 ^ n.factorization 2 + 1 ∧ (¬(f k)^2 ∣ 2 ^ n.factorization 2 + 1) ∧
      ∀ c ∈ n.primeFactors, f k ∣ c ^ n.factorization c + 1 → c = 2) →
    ∀ r ∈ S, B+W < n.factorization r →
      ((Finset.range k).filter (fun i => r ∣ f (i+1)+1)).card ≤ D

def H2 : Prop :=
  ∀ q B W : ℕ, ∃ D : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) →(∀ i < k, f i ∣ f (i+1)+1) →
    (∀ y ∈ P, ¬f k ∣ y+1) →
    (∃ s ∈ S, f k ∣ s ^ n.factorization s + 1 ∧ (¬(f k)^2 ∣ s ^ n.factorization s + 1) ∧
      ∀ c ∈ n.primeFactors, f k ∣ c ^ n.factorization c + 1 → c = s) →
    ∀ r ∈ S, B+W < n.factorization r →
      ((Finset.range k).filter (fun i => r ∣ f (i+1)+1)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1.H2 := by
  classical
  intro binary oddCore q B W
  obtain ⟨D₀, bound₀⟩ := binary q B W
  obtain ⟨D₁, bound₁⟩ := oddCore q B W
  refine ⟨max D₀ D₁, ?_⟩
  intro n hn S spec three hq ne table size P width f k mem edge r hr high
  have elem {t : ℕ} (ht : t ∈ P) : t.Prime ∧ t ≠ 2 := by
    have er := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1)
    exact ⟨Nat.prime_of_mem_primeFactors er.2, er.1⟩
  have rise : ∀ x ∈ P, ∀ y ∈ P, x ∣ y+1 → x < y := by
    intro x hx y hy hd
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
      (elem hx).1 (elem hx).2 (elem hy).1 (elem hy).2 hd
    have := (elem hx).1.two_le
    omega
  obtain ⟨g,m,len,agree,gm,ge,top⟩ := extend_to_top P rise f k mem edge
  have sub : ((Finset.range k).filter (fun i => r ∣ f (i+1)+1)) ⊆
      ((Finset.range m).filter (fun i => r ∣ g (i+1)+1)) := by
    intro i hi
    obtain ⟨il,hd⟩ := Finset.mem_filter.mp hi
    have lt := Finset.mem_range.mp il
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by rwa [agree _ (by omega)]⟩
  apply (Finset.card_le_card sub).trans
  obtain ⟨b,hb,div,once⟩ := endpoint_source hn spec (gm m le_rfl) top
  have simple : ¬(g m)^2 ∣ n := fun d => (Finset.mem_filter.mp (gm m le_rfl)).2
    ((spec _).mpr ⟨(elem (gm m le_rfl)).1,(elem (gm m le_rfl)).2,d⟩)
  have bn : b ∈ n.primeFactors := by
    by_contra h
    have zero : n.factorization b = 0 := Finsupp.notMem_support_iff.mp h
    rw [zero, pow_zero] at div
    exact (elem (gm m le_rfl)).2 ((Nat.prime_dvd_prime_iff_eq (elem (gm m le_rfl)).1 Nat.prime_two).mp div)
  have onlySource := fun c (hc : c ∈ n.primeFactors) (dc : g m ∣ c^n.factorization c + 1) =>
    unique_source hn (elem (gm m le_rfl)).1 (elem (gm m le_rfl)).2 simple hc bn dc div
  rcases Finset.mem_insert.mp hb with rfl|bs
  · exact (bound₀ n hn S spec three hq ne table size width g m gm ge top ⟨div,once,onlySource⟩ r hr high).trans (le_max_left ..)
  · exact (bound₁ n hn S spec three hq ne table size width g m gm ge top ⟨b,bs,div,once,onlySource⟩ r hr high).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R2
