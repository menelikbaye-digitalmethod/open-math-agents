import OMAStatements.S_oeis_a400940
import Mathlib

/-! The halving Recamán walk. Damijanić's odd-column criterion (OEIS A400939,
https://oeis.org/A400939, 30 October 2026) motivates the decomposition below. We use only entries by
addition, treating the initial value as the entry into the column of 1.
Contribution by @minimumnz. -/

namespace OMA.R_oeis_a400940_R1
open OMA.S_oeis_a400940

private lemma next (k : ℕ) :
    history (k+1) = (if (((history k).headD 1) % 2 = 0 ∧ ((history k).headD 1) / 2 ∉ history k) then ((history k).headD 1)/2 else ((history k).headD 1) + (k+2)) :: history k := by
  classical
  rfl

lemma step (k : ℕ) :
    ((history (k+1)).headD 1) = if (((history k).headD 1) % 2 = 0 ∧ ((history k).headD 1) / 2 ∉ history k) then ((history k).headD 1)/2 else ((history k).headD 1) + (k+2) := by
  classical
  simp [next]

lemma mem_history {v k : ℕ} : v ∈ history k ↔ ∃ j ≤ k, ((history j).headD 1)=v := by
  induction k with
  | zero => simp [history,eq_comm]
  | succ k ih =>
    rw [next,List.mem_cons,←step,ih]
    constructor
    · rintro (h|⟨j,b,e⟩)
      · exact ⟨_,le_rfl,h.symm⟩
      · exact ⟨j,by omega,e⟩
    · rintro ⟨j,b,e⟩
      by_cases h : j=k+1
      · exact Or.inl (h ▸ e.symm)
      · exact Or.inr ⟨j,by omega,e⟩

lemma positive (k : ℕ) : 0 < ((history k).headD 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [step]; split
    · rename_i h;have := h.1;omega
    · omega

lemma envelope (k : ℕ) : 2*((history k).headD 1) ≤ (k+1)*(k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [step];split
    · nlinarith [Nat.div_le_self (((history k).headD 1)) 2]
    · nlinarith only [ih]

/-- Any fixed integer occurs only finitely often. After time v an addition
cannot land at v, and a halving can first reach v only once. -/
lemma finite_value (v : ℕ) : ∃ B, ∀ k ≥ B, ((history k).headD 1) ≠ v := by
  by_cases hit : ∃ j, ((history j).headD 1)=v
  · obtain ⟨j,e⟩ := hit
    refine ⟨max j v + 2,?_⟩
    rintro (_|k) late same
    · omega
    rw [step] at same
    split at same
    · rename_i h
      exact h.2 (same ▸ mem_history.mpr ⟨j,by omega,e⟩)
    · omega
  · exact ⟨0,fun k _ same => hit ⟨k,same⟩⟩

lemma escape (v : ℕ) : ∃ B, ∀ k ≥ B, v ≤ ((history k).headD 1) := by
  induction v with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ v ih =>
    obtain ⟨B,b⟩ := ih
    obtain ⟨T,t⟩ := finite_value v
    exact ⟨max B T,fun k hk => lt_of_le_of_ne (b k (by omega)) (t k (by omega)).symm⟩

lemma entry_ancestor (k : ℕ) : ∃ j ≤ k, (match j with | 0 => True | n+1 => ¬ (((history n).headD 1) % 2 = 0 ∧ ((history n).headD 1) / 2 ∉ history n)) ∧ ∃ d : ℕ, ((history j).headD 1)=2^d*((history k).headD 1) := by
  induction k with
  | zero => exact ⟨0,le_rfl,True.intro,0,by simp⟩
  | succ k ih =>
    by_cases h : (((history k).headD 1) % 2 = 0 ∧ ((history k).headD 1) / 2 ∉ history k)
    · obtain ⟨j,b,ent,d,eq⟩ := ih
      have even := h.1
      have half : ((history k).headD 1)=2*((history (k+1)).headD 1) := by rw [step,if_pos h];omega
      exact ⟨j,by omega,ent,d+1,by rw [eq,half,pow_succ];ring⟩
    · exact ⟨k+1,le_rfl,h,0,by simp⟩

lemma hit_half {v : ℕ} (hit : ∃ k, ((history k).headD 1)=2*v) : ∃ k, ((history k).headD 1)=v := by
  obtain ⟨k,e⟩ := hit
  by_cases old : v ∈ history k
  · obtain ⟨j,_,eq⟩ := mem_history.mp old;exact ⟨j,eq⟩
  · have h : (((history k).headD 1) % 2 = 0 ∧ ((history k).headD 1) / 2 ∉ history k) := by rw [e]; simp [old]
    exact ⟨k+1,by rw [step,if_pos h,e];omega⟩

lemma hit_down {u e d : ℕ} (le : e ≤ d) (hit : ∃ k, ((history k).headD 1)=2^d*u) :
    ∃ k, ((history k).headD 1)=2^e*u := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  induction t with
  | zero => simpa using hit
  | succ t ih =>
    apply ih (by omega)
    apply hit_half
    simpa only [← Nat.add_assoc,pow_succ,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hit

/-- Every odd column is discovered by an addition or by the initial 1. -/
def H1 : Prop :=
  let term := fun k => (history k).headD 1
  let entered : ℕ → Prop := fun k => match k with
    | 0 => True
    | n+1 => ¬ (term n % 2 = 0 ∧ term n / 2 ∉ history n)
  ∀ u : ℕ, Odd u → ∃ k, entered k ∧ ∃ e : ℕ, term k = 2^e*u

/-- A discovered odd column is entered by addition arbitrarily late. -/
def H2 : Prop :=
  let term := fun k => (history k).headD 1
  let entered : ℕ → Prop := fun k => match k with
    | 0 => True
    | n+1 => ¬ (term n % 2 = 0 ∧ term n / 2 ∉ history n)
  let column := fun u k => ∃ e : ℕ, term k = 2^e*u
  ∀ u : ℕ, Odd u → (∃ k, entered k ∧ column u k) →
    ∀ B : ℕ, ∃ j ≥ B, entered j ∧ column u j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400940.main := by
  intro discover returnTo m hm
  obtain ⟨e,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
  obtain ⟨B,large⟩ := escape m
  obtain ⟨k,late,_,d,eq'⟩ := returnTo u odd (discover u odd) B
  have up := large k late
  have pos : 0<u := by obtain ⟨i,hi⟩ := odd;omega
  have pw : 2^e ≤ 2^d := Nat.le_of_mul_le_mul_right (by simpa only [eq,eq'] using up) pos
  have le : e ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pw
  rw [eq]
  exact hit_down le ⟨k,eq'⟩

/-- Both subproblems are necessary. A high power in a column must descend
from an entry at least that high, so no finite prefix contains all its entries. -/
theorem converse (surj : type_of% @OMA.S_oeis_a400940.main) : H1 ∧ H2 := by
  have late (u : ℕ) (odd : Odd u) (B : ℕ) : ∃ j ≥ B, (match j with | 0 => True | n+1 => ¬ (((history n).headD 1) % 2 = 0 ∧ ((history n).headD 1) / 2 ∉ history n)) ∧ (∃ e : ℕ, ((history j).headD 1) = 2^e*u) := by
    have pos : 0<u := by obtain ⟨i,hi⟩ := odd;omega
    let M := (B+1)*(B+2)
    let v := 2^(M+1)*u
    have high : M < v := by
      have h := Nat.lt_two_pow_self (n:=M+1)
      dsimp [v];nlinarith [Nat.mul_le_mul_left (2^(M+1)) (show 1 ≤ u by omega)]
    obtain ⟨k,hk⟩ := surj v (by omega)
    change ((history k).headD 1)=v at hk
    obtain ⟨j,_,ent,d,eq⟩ := entry_ancestor k
    have grow : v ≤ ((history j).headD 1) := by
      rw [eq,hk]
      simpa using Nat.mul_le_mul_right v (show 1 ≤ 2^d by exact Nat.one_le_two_pow)
    have jb : B ≤ j := by
      by_contra! small
      have cap := envelope j
      have upper := Nat.mul_le_mul (show j+1 ≤ B+1 by omega) (show j+2 ≤ B+2 by omega)
      dsimp [M] at high
      omega
    exact ⟨j,jb,ent,d+(M+1),by rw [eq,hk,pow_add];dsimp [v];ring⟩
  exact ⟨fun u hu => by obtain ⟨j,_,h⟩ := late u hu 0;exact ⟨j,h⟩,
    fun u hu _ B => late u hu B⟩

private lemma add_run {B L : ℕ}
    (run : ∀ t, B ≤ t → t < L → ¬ (((history t).headD 1) % 2 = 0 ∧ ((history t).headD 1) / 2 ∉ history t)) {a b : ℕ}
    (ba : B ≤ a) (ab : a ≤ b) (bl : b ≤ L) :
    2*((history b).headD 1) + (a+1)*(a+2) = (b+1)*(b+2) + 2*((history a).headD 1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ab
  clear ab
  induction j with
  | zero => simp [Nat.add_comm]
  | succ j ih =>
    have prev := ih (by omega)
    have no := run (a+j) (by omega) (by omega)
    rw [show a+(j+1)=(a+j)+1 by omega,step,if_neg no]
    nlinarith only [prev]

private lemma late_half_index {B L k i : ℕ}
    (run : ∀ t, B ≤ t → t < L → ¬ (((history t).headD 1) % 2 = 0 ∧ ((history t).headD 1) / 2 ∉ history t))
    (big : 4*(B+4) ≤ k) (endk : k ≤ L)
    (land : 2*((history i).headD 1)=((history k).headD 1)) : k < 2*i := by
  by_contra! early
  have base := add_run run le_rfl (show B ≤ k by omega) endk
  have env := envelope i
  have small := Nat.mul_le_mul (show 2*(i+1) ≤ k+2 by omega)
    (show 2*(i+2) ≤ k+4 by omega)
  have sub := Nat.mul_le_mul (show 4*(B+1) ≤ k by omega) (show 4*(B+2) ≤ k by omega)
  nlinarith only [base,env,small,sub,land,Nat.zero_le (((history B).headD 1)),big]

/-- Every interval of transitions from B through 4(B+4)+3 contains a
halving. Long addition runs would force two adjacent even values to have
previously seen halves in a portion of the run where the gaps are too large. -/
theorem forced_halving (B : ℕ) :
    ∃ k, B ≤ k ∧ k ≤ 4*(B+4)+3 ∧ (((history k).headD 1) % 2 = 0 ∧ ((history k).headD 1) / 2 ∉ history k) := by
  classical
  by_contra! no
  let K := 4*(B+4)
  let L := K+4
  have run : ∀ t, B ≤ t → t < L → ¬ (((history t).headD 1) % 2 = 0 ∧ ((history t).headD 1) / 2 ∉ history t) := fun t lo hi =>
    fun h => h.2 (no t lo (by dsimp [L,K] at hi; omega) h.1)
  have add (t : ℕ) (lo : B ≤ t) (hi : t < L) :
      ((history (t+1)).headD 1)=((history t).headD 1)+(t+2) := by rw [step,if_neg (run t lo hi)]
  have bk : B ≤ K := by dsimp [K];omega
  obtain ⟨k,big,last,ev,ev'⟩ : ∃ k, K ≤ k ∧ k+1 < L ∧
      ((history k).headD 1) % 2=0 ∧ ((history (k+1)).headD 1)%2=0 := by
    have a := add K bk (by dsimp [L];omega)
    have b := add (K+1) (by omega) (by dsimp [L];omega)
    have c := add (K+2) (by omega) (by dsimp [L];omega)
    change ((history (K+2)).headD 1) = ((history (K+1)).headD 1) + (K+1+2) at b
    have even : K%2=0 := by dsimp [K];omega
    by_cases hit : ((history K).headD 1) % 2=0
    · exact ⟨K,le_rfl,by dsimp [L];omega,hit,by omega⟩
    · have ve : ((history (K+2)).headD 1)%2=0 := by omega
      exact ⟨K+2,by omega,by dsimp [L];omega,ve,by omega⟩
  have seen {j : ℕ} (lo : B ≤ j) (hi : j<L) (even : ((history j).headD 1)%2=0) :
      ∃ i ≤ j, 2*((history i).headD 1)=((history j).headD 1) := by
    have notHalf := run j lo hi
    have old : ((history j).headD 1)/2 ∈ history j := by
      by_contra h;exact notHalf ⟨even,h⟩
    obtain ⟨i,small,eq⟩ := mem_history.mp old
    exact ⟨i,small,by omega⟩
  obtain ⟨i,ik,ai⟩ := seen (by omega : B≤k) (by omega) ev
  obtain ⟨j,jk,aj⟩ := seen (by omega : B≤k+1) last ev'
  have li := late_half_index run big (by omega) ai
  have lj := late_half_index run (show K≤k+1 by omega) last.le aj
  have delta := add k (by omega) (by omega)
  have mono : ∀ x y, B≤x → x≤y → y≤L → ((history x).headD 1) ≤ ((history y).headD 1) := by
    intro x y bx xy yl
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le xy
    clear xy
    induction z with
    | zero => simp
    | succ z ih =>
      have h := add (x+z) (by omega) (by omega)
      have q := ih (by omega)
      change ((history x).headD 1) ≤ ((history ((x+z)+1)).headD 1)
      omega
  have bi : B ≤ i := by dsimp [K] at big;omega
  have bj : B ≤ j := by dsimp [K] at big;omega
  have ij : i<j := by
    by_contra! bad
    have h := mono j i bj bad (by omega)
    omega
  have gap := add i bi (by omega)
  have rest := mono (i+1) j (by omega) ij (by omega)
  omega

/-- Each transition has a distinct code. A fresh halving target is encoded
twice, while the endpoints of an addition determine its time by subtraction. -/
lemma prefix_count (N : ℕ) (S : Finset ℕ) (covers : ∀ i ≤ N, ((history i).headD 1) ∈ S) :
    N ≤ S.card * S.card := by
  classical
  let code (i : ℕ) : ℕ × ℕ := (if (((history i).headD 1) % 2 = 0 ∧ ((history i).headD 1) / 2 ∉ history i) then ((history (i+1)).headD 1) else ((history i).headD 1), ((history (i+1)).headD 1))
  have fresh {i j : ℕ} (hi : (((history i).headD 1) % 2 = 0 ∧ ((history i).headD 1) / 2 ∉ history i)) (hj : (((history j).headD 1) % 2 = 0 ∧ ((history j).headD 1) / 2 ∉ history j))
      (eq : ((history (i+1)).headD 1) = ((history (j+1)).headD 1)) : i = j := by
    have apart {x y : ℕ} (h : (((history y).headD 1) % 2 = 0 ∧ ((history y).headD 1) / 2 ∉ history y)) (lt : x < y)
        (same : ((history (x+1)).headD 1) = ((history (y+1)).headD 1)) : False := by
      rw [step y,if_pos h] at same
      exact h.2 (mem_history.mpr ⟨x+1,lt,same⟩)
    rcases lt_trichotomy i j with h | h | h
    · exact (apart hj h eq).elim
    · exact h
    · exact (apart hi h eq.symm).elim
  have bound := Finset.card_le_card_of_injOn (s := Finset.range N) (t := S ×ˢ S) code
  rw [Finset.card_range,Finset.card_product] at bound
  apply bound
  · intro i hi
    have lt := Finset.mem_range.mp hi
    apply Finset.mem_product.mpr
    refine ⟨?_,covers (i+1) (by omega)⟩
    change (if (((history i).headD 1) % 2 = 0 ∧ ((history i).headD 1) / 2 ∉ history i) then ((history (i+1)).headD 1) else ((history i).headD 1)) ∈ S
    split <;> apply covers <;> omega
  · intro i _ j _ eq
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    change ((history (i+1)).headD 1) = ((history (j+1)).headD 1) at b
    change (if (((history i).headD 1) % 2 = 0 ∧ ((history i).headD 1) / 2 ∉ history i) then ((history (i+1)).headD 1) else ((history i).headD 1)) = (if (((history j).headD 1) % 2 = 0 ∧ ((history j).headD 1) / 2 ∉ history j) then ((history (j+1)).headD 1) else ((history j).headD 1)) at a
    by_cases hi : (((history i).headD 1) % 2 = 0 ∧ ((history i).headD 1) / 2 ∉ history i) <;> by_cases hj : (((history j).headD 1) % 2 = 0 ∧ ((history j).headD 1) / 2 ∉ history j)
    · exact fresh hi hj b
    · rw [if_pos hi,if_neg hj] at a
      rw [step j,if_neg hj] at b
      omega
    · rw [if_neg hi,if_pos hj] at a
      rw [step i,if_neg hi] at b
      omega
    · rw [if_neg hi,if_neg hj] at a
      rw [step i,if_neg hi,step j,if_neg hj] at b
      omega

private lemma exp_room (n : ℕ) : (n+1)*(16*n+37) < 2^(4*n+8) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 4*(n+1)+8=(4*n+8)+4 by omega,pow_add]
    norm_num
    nlinarith only [ih,Nat.zero_le n,Nat.zero_le (n*n)]

/-- The walk visits arbitrarily large odd integers, unconditionally. -/
theorem unbounded_odd_visits (M : ℕ) : ∃ u > M, Odd u ∧ ∃ k, ((history k).headD 1)=u := by
  classical
  by_contra! bounded
  let p := 4*M+8
  let T := 2^p
  let N := T*T
  let boxes := Finset.range (M+1) ×ˢ Finset.range (16*M+37)
  let S := boxes.image (fun q : ℕ × ℕ => 2^q.2*q.1)
  have tn : 0 < N := by dsimp [N,T]; positivity
  have cap : (4*N)*(4*N) = 2^(16*M+36) := by
    dsimp [N,T,p]
    rw [show 16*M+36 = ((4*M+8)+(4*M+8)+2)+((4*M+8)+(4*M+8)+2) by omega]
    simp only [pow_add]
    ring
  have covers (i : ℕ) (hi : i ≤ N) : ((history i).headD 1) ∈ S := by
    obtain ⟨e,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt (positive i))
    have hit := hit_down (show 0 ≤ e by omega) ⟨i,eq⟩
    simp only [pow_zero,one_mul] at hit
    have um : u ≤ M := by
      by_contra! large
      obtain ⟨k,found⟩ := hit
      exact bounded u large odd k found
    have up : 1 ≤ u := by obtain ⟨r,hr⟩ := odd;omega
    have hpow : 2^e ≤ ((history i).headD 1) := by
      rw [eq]
      simpa using Nat.mul_le_mul_left (2^e) up
    have sz := Nat.mul_le_mul (show i+1 ≤ 4*N by omega) (show i+2 ≤ 4*N by omega)
    rw [cap] at sz
    have envelopeI := envelope i
    have eb := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (show 2^e ≤ 2^(16*M+36) by omega)
    exact Finset.mem_image.mpr ⟨(u,e),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,eq.symm⟩
  have count := prefix_count N S covers
  have size : S.card ≤ (M+1)*(16*M+37) := by
    simpa [S,boxes] using (Finset.card_image_le (s := boxes) (f := fun q : ℕ × ℕ => 2^q.2*q.1))
  have small : S.card < T := lt_of_le_of_lt size (exp_room M)
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_lt_of_le small small.le (by dsimp [T]; positivity))) count

end OMA.R_oeis_a400940_R1
