import OMAStatements.S_mse_2161989

namespace OMA.R_mse_2161989_R2

open OMA.S_mse_2161989

def H1 : Prop := ∀ s : ℕ, 61 < s → ¬ s.Prime → ¬ IsSquare s →
    226153980 ≤ f s → s ≤ 2 * (f s)^2 + 4 →
    ∃ n < s, ¬ IsSquare n ∧ f s ≤ f n

def H2 : Prop := ∀ p s : ℕ, p.Prime → p < s → 61 < s → ¬ s.Prime → ¬ IsSquare s →
    226153980 ≤ f p → s ≤ 2 * (f p)^2 + 4 →
    (∀ n < s, ¬ IsSquare n → f n ≤ f p) → IsSquare (s * (f p)^2 + 1) →
    ∃ c : ℕ, 0 < c ∧ c < f p ∧ IsSquare (s * c^2 + 1)

section Certificates

private theorem minimum_mem {d : ℕ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    0 < f d ∧ IsSquare (d * (f d)^2 + 1) := by
  obtain ⟨unit, _, positive⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show (0 : ℤ) < d by exact_mod_cast hd) (fun h => hns (Int.isSquare_natCast_iff.mp h))
  apply Nat.sInf_mem (s := {c : ℕ | 0 < c ∧ IsSquare (d * c^2 + 1)})
  refine ⟨unit.y.toNat, by omega, Int.isSquare_natCast_iff.mp ⟨unit.x, ?_⟩⟩
  push_cast
  rw [Int.toNat_of_nonneg positive.le, ← sq, unit.prop_x, add_comm]

private theorem minimum_le {d c : ℕ} (hp : 0 < c) (hs : IsSquare (d * c^2 + 1)) : f d ≤ c :=
  Nat.sInf_le (show c ∈ {n : ℕ | 0 < n ∧ IsSquare (d * n^2 + 1)} from ⟨hp, hs⟩)

private theorem prime_bound {p : ℕ} (hp : p.Prime) : p ≤ (f p)^2 + 2 := by
  obtain ⟨positive, x, eqx⟩ := minimum_mem hp.pos hp.prime.not_isSquare
  have eqn : (x : ℤ)^2 = (p : ℤ) * (f p : ℤ)^2 + 1 := by
    exact_mod_cast (show x^2 = p * (f p)^2 + 1 by simpa [sq] using eqx.symm)
  have ppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have ypos : (0 : ℤ) < f p := by exact_mod_cast positive
  have xp : (1 : ℤ) < x := by
    have zpos := mul_pos ppos (pow_pos ypos 2)
    have gt : (1 : ℤ)^2 < (x : ℤ)^2 := by nlinarith only [eqn, zpos]
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp gt
  have divides : (p : ℤ) ∣ ((x : ℤ) - 1) * ((x : ℤ) + 1) :=
    ⟨(f p : ℤ)^2, by nlinarith only [eqn]⟩
  have upper : (p : ℤ) ≤ (x : ℤ) + 1 := by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp divides with left | right
    · have := Int.le_of_dvd (by omega : (0 : ℤ) < x - 1) left
      omega
    · exact Int.le_of_dvd (by omega) right
  have squares : ((p : ℤ) - 1)^2 ≤ (x : ℤ)^2 :=
    (sq_le_sq₀ (by omega) (by positivity)).mpr (by omega)
  by_contra! bad
  have badi : (f p : ℤ)^2 + 2 < (p : ℤ) := by exact_mod_cast bad
  have impossible := mul_lt_mul_of_pos_left badi ppos
  nlinarith only [eqn, squares, impossible]

private theorem small_denominator {s : ℕ} (hs : 46 < s) (bound : 2 * (f s)^2 + 4 < s) :
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p := by
  obtain ⟨p, hp, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul ((s - 1) / 2) (by omega)
  refine ⟨p, hp, by omega, ?_⟩
  by_contra! hn
  have squares := Nat.pow_le_pow_left hn 2
  have lower := prime_bound hp
  omega

private theorem finite_exclusion (d shift limit : ℕ)
    (checked : ∀ j : Fin limit, j.val = 0 ∨ ¬ IsSquare ((d : ℤ) * (j.val : ℤ)^2 - shift))
    {t : ℤ} (pos : 0 < t) (small : t < limit) : ¬ IsSquare ((d : ℤ) * t^2 - shift) := by
  let idx : Fin limit := ⟨t.toNat, by omega⟩
  have coe : (idx.val : ℤ) = t := Int.toNat_of_nonneg pos.le
  rcases checked idx with zero | notSquare
  · have : t.toNat = 0 := zero
    omega
  · simpa only [coe] using notSquare

private theorem negative_seed {d a b : ℕ} (hp : d.Prime) (hb : 0 < b)
    (hn : a^2 + 1 = d * b^2)
    (least : ∀ t : ℤ, 0 < t → t < b → ¬ IsSquare ((d : ℤ) * t^2 - 1)) : 2*a*b ≤ f d := by
  obtain ⟨pos, x, eqx⟩ := minimum_mem hp.pos hp.prime.not_isSquare
  let y : ℤ := f d
  have posy : 0 < y := by dsimp only [y]; exact_mod_cast pos
  have norm : (a : ℤ)^2 + 1 = (d : ℤ) * (b : ℤ)^2 := by exact_mod_cast hn
  have eqn : (x : ℤ)^2 = (d : ℤ)*y^2 + 1 := by
    dsimp only [y]
    exact_mod_cast (show x^2 = d * (f d)^2 + 1 by simpa [sq] using eqx.symm)
  by_contra! tooSmall
  have small : y < 2*(a : ℤ)*b := by dsimp only [y]; exact_mod_cast tooSmall
  have energy : ((b : ℤ)*x)^2 - ((a : ℤ)*y)^2 = (b : ℤ)^2 + y^2 := by
    linear_combination (b : ℤ)^2 * eqn - y^2 * norm
  have gt : ((a : ℤ)*y)^2 < ((b : ℤ)*x)^2 := by
    have bypos : (0 : ℤ) < (b : ℤ)^2 := by positivity
    linarith only [energy, bypos, sq_nonneg y]
  have lower : 0 < (b : ℤ)*x - a*y :=
    sub_pos.mpr ((sq_lt_sq₀ (by positivity) (by positivity)).mp gt)
  have delta : ((a : ℤ)*y+b)^2 - ((b : ℤ)*x)^2 = y*(2*a*b-y) := by linear_combination -energy
  have prod := mul_pos posy (sub_pos.mpr small)
  have lt : ((b : ℤ)*x)^2 < ((a : ℤ)*y+b)^2 := by linarith only [prod, delta]
  have upper : (b : ℤ)*x - a*y < b := by
    have := (sq_lt_sq₀ (by positivity) (by positivity)).mp lt
    linarith only [this]
  apply least _ lower upper
  refine ⟨(a : ℤ)*x - d*b*y, ?_⟩
  rw [← sq]
  linear_combination -((a : ℤ)^2-d*(b : ℤ)^2) * eqn - norm

private theorem lower13 : 180 ≤ f 13 := by
  apply negative_seed (a := 18) (b := 5) (by decide) (by decide) (by decide)
  exact fun _ h k => finite_exclusion 13 1 5 (by decide +kernel) h k

private theorem lower53 : 9100 ≤ f 53 := by
  apply negative_seed (a := 182) (b := 25) (by decide) (by decide) (by decide)
  exact fun _ h k => finite_exclusion 53 1 25 (by decide +kernel) h k

private theorem lower61 : 226153980 ≤ f 61 := by
  apply negative_seed (a := 29718) (b := 3805) (by decide) (by decide) (by decide)
  intro t pos bound
  rintro ⟨root, eqroot⟩
  let v := |root|
  have vpos : 0 ≤ v := abs_nonneg _
  have norm : v^2 = 61*t^2 - 1 := by
    rw [show v^2 = root^2 from sq_abs root]
    simpa [sq] using eqroot.symm
  have energy : (453*t)^2 - (58*v)^2 = 5*t^2 + 58^2 := by linear_combination -58^2 * norm
  have gap : (58*v)^2 - (453*t-21)^2 = (3805-t)*(5*t-1) := by linear_combination 58^2 * norm
  have lo : 0 < 453*t-58*v := by
    have hsq : (58*v)^2 < (453*t)^2 := by nlinarith only [energy, sq_nonneg t]
    exact sub_pos.mpr ((sq_lt_sq₀ (by positivity) (by positivity)).mp hsq)
  have prod : 0 < (3805-t)*(5*t-1) := mul_pos (by omega) (by omega)
  have hi : 453*t-58*v < 21 := by
    have hsq : (453*t-21)^2 < (58*v)^2 := by linarith only [gap, prod]
    have := (sq_lt_sq₀ (by omega) (by positivity)).mp hsq
    omega
  apply finite_exclusion 61 5 21 (by decide +kernel) lo hi
  refine ⟨453*v-3538*t, ?_⟩
  rw [← sq]
  linear_combination -5 * norm

private theorem initial {s : ℕ} (hs : s ≤ 61) (hn : ¬ s.Prime) (hns : ¬ IsSquare s) :
    f s < 9100 ∧ (46 < s → s < 53 → f s < 180) := by
  let den : List ℕ := [0,0,0,0,0,0,2,0,1,0,6,0,2,0,4,1,0,0,4,0,2,12,42,0,1,0,10,5,24,0,2,
    0,3,4,6,1,0,0,6,4,3,0,2,0,30,24,3588,0,1,0,14,7,90,0,66,12,2,20,2574,0,4,0]
  have tested : ∀ j : Fin 62, j.val.Prime ∨ IsSquare j.val ∨
      (0 < den[j.val]! ∧ IsSquare (j.val * den[j.val]!^2 + 1) ∧ den[j.val]! < 9100 ∧
      (46 < j.val → j.val < 53 → den[j.val]! < 180)) := by decide +kernel
  rcases tested ⟨s, by omega⟩ with prime | square | ⟨positive, solution, limit, low⟩
  · exact (hn prime).elim
  · exact (hns square).elim
  · have le := minimum_le positive solution
    exact ⟨le.trans_lt limit, fun h k => le.trans_lt (low h k)⟩

end Certificates

theorem main : H1 → H2 → type_of% @OMA.S_mse_2161989.main := by
  intro records ties s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs hn hns
    by_cases early : s ≤ 61
    · obtain ⟨limit, low⟩ := initial early hn hns
      by_cases first : s < 53
      · exact ⟨13, by decide, by omega, (low hs first).trans_le lower13⟩
      · have ne : s ≠ 53 := fun eq => hn (eq ▸ (by decide : Nat.Prime 53))
        exact ⟨53, by decide, by omega, limit.trans_le lower53⟩
    have late : 61 < s := by omega
    by_cases low : f s < 226153980
    · exact ⟨61, by decide, late, low.trans_le lower61⟩
    by_cases small : 2 * (f s)^2 + 4 < s
    · exact small_denominator hs small
    by_contra noPrime
    have primeLe {p : ℕ} (hp : p.Prime) (lt : p < s) : f p ≤ f s := by
      by_contra! greater
      exact noPrime ⟨p, hp, lt, greater⟩
    have compositeLt {n : ℕ} (lt : n < s) (hnp : ¬ n.Prime) (hnsn : ¬ IsSquare n) : f n < f s := by
      by_cases beyond : 46 < n
      · obtain ⟨p, hp, smaller, greater⟩ := ih n lt beyond hnp hnsn
        exact greater.trans_le (primeLe hp (smaller.trans lt))
      · have := (initial (s := n) (by omega) hnp hnsn).1
        omega
    have allLe : ∀ n < s, ¬ IsSquare n → f n ≤ f s := by
      intro n lt hnsn
      by_cases hpn : n.Prime
      · exact primeLe hpn lt
      · exact (compositeLt lt hpn hnsn).le
    obtain ⟨p, lt, hnsn, ge⟩ := records s late hn hns (by omega) (by omega)
    have hp : p.Prime := by
      by_contra hnp
      exact (not_lt_of_ge ge) (compositeLt lt hnp hnsn)
    have eq : f p = f s := le_antisymm (allLe p lt hnsn) ge
    have obstruction := ties p s hp lt late hn hns
    rw [eq] at obstruction
    obtain ⟨c, hc, smaller, square⟩ := obstruction (by omega) (by omega) allLe
      (minimum_mem (by omega : 0 < s) hns).2
    exact (not_lt_of_ge (minimum_le hc square)) smaller

end OMA.R_mse_2161989_R2
