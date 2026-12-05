import FormalConjectures.OEIS.«236511»

-- Credit: @perturbedmuffin

/-!
A prime quadruplet above 5 starts at 11 modulo 30. Separate the supply of
quadruplets, occupancy of that residue by the totient expression, and a
dispersion bound on their intersection in the interval (n, 3n].
-/

namespace OMA.R_OeisA236511_conjecture_R2

/-- The finite range already searched for the original conjecture. -/
def H1 : Prop := ∀ n : ℕ, 1075 < n → n ≤ 50000 → 0 < OeisA236511.a n

/-- Supply of prime quadruplets in the selected interval. -/
def H2 : Prop := ∀ n : ℕ, 50000 < n →
  ∃ p : ℕ, n < p ∧ p ≤ 3 * n ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime

/-- A totient candidate in the relevant residue class, independent of primality. -/
def H3 : Prop := ∀ n : ℕ, 50000 < n →
  let F := fun k : ℕ => 3 * k.totient + (n - k).totient - 1
  let I := (Finset.Ioc n (3 * n)).filter fun p => p % 30 = 11
  ((Finset.Ico 1 n).filter fun k => F k ∈ I).Nonempty

/-- A lower bound for the joint count, relative to uniform dispersion
within the admissible residue class. -/
def H4 : Prop := ∀ n : ℕ, 50000 < n →
  let F := fun k : ℕ => 3 * k.totient + (n - k).totient - 1
  let I := (Finset.Ioc n (3 * n)).filter fun p => p % 30 = 11
  let G := I.filter fun p => p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime
  let D := (Finset.Ico 1 n).filter fun k => F k ∈ I
  let W := D.filter fun k => F k ∈ G
  D.card * G.card ≤ 8 * I.card * W.card

lemma quadruplet_residue {p : ℕ} (h : 5 < p) (hp : p.Prime) (h₂ : (p + 2).Prime)
    (h₆ : (p + 6).Prime) (h₈ : (p + 8).Prime) : p % 30 = 11 := by
  have avoid {m d : ℕ} (hm : m.Prime) (hd : 1 < d) (hlt : d < m) : m % d ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime hm).mp (Nat.dvd_of_mod_eq_zero hz) with heq | heq <;> omega
  have p₂ := avoid hp (by decide : 1 < 2) (by omega : 2 < p)
  have p₃ := avoid hp (by decide : 1 < 3) (by omega : 3 < p)
  have q₃ := avoid h₂ (by decide : 1 < 3) (by omega : 3 < p + 2)
  have p₅ := avoid hp (by decide : 1 < 5) h
  have q₅ := avoid h₂ (by decide : 1 < 5) (by omega : 5 < p + 2)
  have r₅ := avoid h₆ (by decide : 1 < 5) (by omega : 5 < p + 6)
  have s₅ := avoid h₈ (by decide : 1 < 5) (by omega : 5 < p + 8)
  have hmod₂ : p % 2 = 1 := by omega
  have hmod₃ : p % 3 = 2 := by omega
  have hmod₅ : p % 5 = 1 := by
    rw [Nat.add_mod p 2 5] at q₅
    rw [Nat.add_mod p 6 5] at r₅
    rw [Nat.add_mod p 8 5] at s₅
    have hlt : p % 5 < 5 := Nat.mod_lt _ (by decide)
    interval_cases hrem : p % 5 <;> simp_all
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA236511.conjecture := by
  intro initial supply occupancy dispersion n hn
  by_cases hsmall : n ≤ 50000
  · exact initial n hn hsmall
  have hlarge : 50000 < n := by omega
  let F := fun k : ℕ => 3 * k.totient + (n - k).totient - 1
  let I := (Finset.Ioc n (3 * n)).filter fun p => p % 30 = 11
  let G := I.filter fun p => p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime
  let D := (Finset.Ico 1 n).filter fun k => F k ∈ I
  let W := D.filter fun k => F k ∈ G
  have hD : D.Nonempty := occupancy n hlarge
  obtain ⟨p, hp₁, hp₂, hp, hpplus₂, hpplus₆, hpplus₈⟩ := supply n hlarge
  have hpI : p ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_Ioc.mpr ⟨hp₁, hp₂⟩, quadruplet_residue (by omega) hp hpplus₂ hpplus₆ hpplus₈⟩
  have hG : G.Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨hpI, hp, hpplus₂, hpplus₆, hpplus₈⟩⟩
  have hpositive := Nat.mul_pos (Finset.card_pos.mpr hD) (Finset.card_pos.mpr hG)
  have hcount : D.card * G.card ≤ 8 * I.card * W.card := dispersion n hlarge
  have hW : W.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have hz : W.card = 0 := by omega
    rw [hz, Nat.mul_zero] at hcount
    omega
  obtain ⟨k, hk⟩ := hW
  obtain ⟨hkD, hkG⟩ := Finset.mem_filter.mp hk
  obtain ⟨hkRange, _⟩ := Finset.mem_filter.mp hkD
  obtain ⟨_, hgood⟩ := Finset.mem_filter.mp hkG
  unfold OeisA236511.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨k, hkRange, ?_⟩
  change 0 < if (F k).Prime ∧ (F k + 2).Prime ∧ (F k + 6).Prime ∧ (F k + 8).Prime then 1 else 0
  rw [if_pos hgood]
  norm_num

end OMA.R_OeisA236511_conjecture_R2
