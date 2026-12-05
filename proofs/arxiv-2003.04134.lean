import OMAStatements.S_arxiv_2003_04134

namespace OMA.S_arxiv_2003_04134

private theorem divisor_pos {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) : 0 < d :=
  Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩)

private theorem odd_factors {a b : ℕ} (h : (a * b) % 2 = 1) :
    a % 2 = 1 ∧ b % 2 = 1 := by
  rw [Nat.mul_mod] at h
  constructor
  · by_contra! he
    have hz : a % 2 = 0 := by omega
    simp [hz] at h
  · by_contra! he
    have hz : b % 2 = 0 := by omega
    simp [hz] at h

private theorem even_left {a b : ℕ} (h : (a * b) % 2 = 0) (hb : b % 2 = 1) :
    a % 2 = 0 := by
  rwa [Nat.mul_mod, hb, mul_one, Nat.mod_mod] at h

private theorem cofactor_mem {n d : ℕ} (hd : d ∈ n.divisors) : n / d ∈ n.divisors := by
  obtain ⟨h, hn⟩ := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨⟨d, (Nat.div_mul_cancel h).symm⟩, hn⟩

private theorem cofactor_twice {n d : ℕ} (hd : d ∈ n.divisors) : n / (n / d) = d := by
  have hpos := Nat.pos_of_mem_divisors (cofactor_mem hd)
  have hn := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  calc
    n / (n / d) = (n / d * d) / (n / d) := congrArg (fun z => z / (n / d)) hn.symm
    _ = d := Nat.mul_div_cancel_left d hpos

private theorem double_divisor {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (he : (n / d) % 2 = 0) : 2 * d ∣ n ∧ n / (2 * d) = n / d / 2 := by
  have heq : n / d = 2 * (n / d / 2) := by omega
  have hmul : (2 * d) * (n / d / 2) = n := by
    calc
      (2 * d) * (n / d / 2) = (2 * (n / d / 2)) * d := by ac_rfl
      _ = n / d * d := congrArg (· * d) heq.symm
      _ = n := Nat.div_mul_cancel hd
  exact ⟨⟨_, hmul.symm⟩, by
    calc
      n / (2 * d) = ((2 * d) * (n / d / 2)) / (2 * d) :=
        congrArg (· / (2 * d)) hmul.symm
      _ = _ := Nat.mul_div_cancel_left _ (by have := divisor_pos hn hd; omega)⟩

private theorem divisor_count (n : ℕ) (hn : 0 < n) :
    (D n).card = (n.divisors.filter fun d => d % 4 ≠ 2).card := by
  by_cases he : n % 2 = 0
  · let evenDiv := n.divisors.filter fun d => d % 2 = 0
    calc
      (D n).card = evenDiv.card := by
        apply Finset.card_bij' (fun k _ => n / k) (fun k _ => n / k)
        · intro k hk
          obtain ⟨hk, hq⟩ := Finset.mem_filter.mp hk
          exact Finset.mem_filter.mpr ⟨cofactor_mem hk, hq.trans he⟩
        · intro q hq
          obtain ⟨hq, hqe⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨cofactor_mem hq, by rw [cofactor_twice hq, hqe, he]⟩
        · intro k hk
          exact cofactor_twice (Finset.mem_filter.mp hk).1
        · intro q hq
          exact cofactor_twice (Finset.mem_filter.mp hq).1
      _ = (n.divisors.filter fun d => d % 4 ≠ 2).card := by
        refine Finset.card_bij' (s := evenDiv) (t := n.divisors.filter fun d => d % 4 ≠ 2)
          (fun d _ => if d % 4 = 2 then d / 2 else d)
          (fun d _ => if d % 2 = 1 then 2 * d else d) ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨hd, hde⟩ := Finset.mem_filter.mp hd
          by_cases hr : d % 4 = 2
          · have hhalf : d / 2 ∣ d := ⟨2, by omega⟩
            have hodd : d / 2 % 4 ≠ 2 := by omega
            simp only [if_pos hr]
            exact Finset.mem_filter.mpr
              ⟨Nat.mem_divisors.mpr ⟨hhalf.trans (Nat.dvd_of_mem_divisors hd), hn.ne'⟩, hodd⟩
          · simp only [if_neg hr]
            exact Finset.mem_filter.mpr ⟨hd, hr⟩
        · intro d hd
          obtain ⟨hd, _⟩ := Finset.mem_filter.mp hd
          by_cases hr : d % 2 = 1
          · have hdiv := Nat.dvd_of_mem_divisors hd
            have hq : (n / d) % 2 = 0 := by
              apply even_left (b := d) _ hr
              rwa [Nat.div_mul_cancel hdiv]
            simp only [if_pos hr]
            exact Finset.mem_filter.mpr
              ⟨Nat.mem_divisors.mpr ⟨(double_divisor hn hdiv hq).1, hn.ne'⟩, by omega⟩
          · simp only [if_neg hr]
            exact Finset.mem_filter.mpr ⟨hd, by omega⟩
        · intro d hd
          have hde := (Finset.mem_filter.mp hd).2
          by_cases hr : d % 4 = 2
          · have hodd : d / 2 % 2 = 1 := by omega
            simp only [if_pos hr, if_pos hodd]
            omega
          · have hne : d % 2 ≠ 1 := by omega
            simp [hr, hne]
        · intro d hd
          have hdf := (Finset.mem_filter.mp hd).2
          by_cases hr : d % 2 = 1
          · have h2 : (2 * d) % 4 = 2 := by omega
            simp [hr, h2]
          · simp [hr, hdf]
  · have nodd : n % 2 = 1 := by omega
    have parity {d} (hd : d ∈ n.divisors) : (n / d) % 2 = 1 ∧ d % 2 = 1 := by
      apply odd_factors
      rwa [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
    have hD : D n = n.divisors := by
      ext d
      exact ⟨fun h => (Finset.mem_filter.mp h).1,
        fun h => Finset.mem_filter.mpr ⟨h, (parity h).1.trans nodd.symm⟩⟩
    have hgood : (n.divisors.filter fun d => d % 4 ≠ 2) = n.divisors := by
      ext d
      refine ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, ?_⟩⟩
      have := (parity h).2
      omega
    rw [hD, hgood]

private theorem partition_classes (n : ℕ) (hn : 0 < n) (m : ℕ) (hm : m ∈ Finset.Icc 1 n) :
    ∃! k, k ∈ D n ∧ C n k m := by
  let g := n.gcd m
  have hd : g ∣ n := Nat.gcd_dvd_left n m
  have hg : g ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩
  have double_forces {k : ℕ} (hk : k ∈ D n) (hk4 : (n / k) % 4 = 2)
      (hkg : g = 2 * k) : g ∉ D n := by
    have hke : (n / k) % 2 = 0 := by omega
    have hn0 := (Finset.mem_filter.mp hk).2
    have hdiv := (double_divisor hn (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1) hke).2
    intro h
    have hp := (Finset.mem_filter.mp h).2
    rw [hkg, hdiv] at hp
    omega
  by_cases h : g ∈ D n
  · refine ⟨g, ⟨h, hm, Or.inl rfl⟩, ?_⟩
    intro k hk
    rcases hk.2.2 with heq | ⟨hk4, heq⟩
    · exact heq.symm
    · exact (double_forces hk.1 hk4 heq h).elim
  · have hneq : (n / g) % 2 ≠ n % 2 := fun heq => h (Finset.mem_filter.mpr ⟨hg, heq⟩)
    have hmul := Nat.div_mul_cancel hd
    have hn0 : n % 2 = 0 := by
      by_contra! hno
      have hodd : (n / g * g) % 2 = 1 := by rw [hmul]; omega
      have := (odd_factors hodd).1
      omega
    have hgo : (n / g) % 2 = 1 := by omega
    have hge : g % 2 = 0 := by
      apply even_left (b := n / g) _ hgo
      rwa [mul_comm, hmul]
    let k := g / 2
    have heq : g = 2 * k := by dsimp [k]; omega
    have hkd : k ∣ n := (show k ∣ g from ⟨2, by omega⟩).trans hd
    have hkpos := divisor_pos hn hkd
    have hquot : n / k = 2 * (n / g) := by
      calc
        n / k = (k * (2 * (n / g))) / k := by
          congr 1
          calc
            n = (n / g) * g := hmul.symm
            _ = k * (2 * (n / g)) := by rw [heq]; ac_rfl
        _ = _ := Nat.mul_div_cancel_left _ hkpos
    refine ⟨k, ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkd, hn.ne'⟩, by rw [hquot]; omega⟩,
      hm, Or.inr ⟨by rw [hquot]; omega, heq⟩⟩, ?_⟩
    intro j hj
    rcases hj.2.2 with hjg | ⟨_, hjg⟩
    · change g = j at hjg
      exact (h (hjg.symm ▸ hj.1)).elim
    · change g = 2 * j at hjg
      omega

end OMA.S_arxiv_2003_04134

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_04134.main := by
  intro n hn
  exact ⟨OMA.S_arxiv_2003_04134.divisor_count n hn,
    OMA.S_arxiv_2003_04134.partition_classes n hn⟩
