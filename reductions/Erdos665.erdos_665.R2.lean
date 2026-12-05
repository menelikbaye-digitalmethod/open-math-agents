import FormalConjectures.ErdosProblems.«665»

-- Reduction of Erdős Problem 665
-- Credit: @ashwal

/-! Bounded gaps between plane orders supporting a bounded-load point set of
order size suffice. The finite truncation in H2 removes complete concurrent
lines and a portion of the point set. This extends the pencil-and-conic
construction of Erdős and Larson (1982) to abstract projective planes. -/
namespace OMA.R_Erdos665_erdos_665_R2
open Configuration Finset Filter
open scoped Classical

/-- Every sufficiently large integer starts a bounded window containing an
order q with a plane and a q-point set of uniformly bounded line load. -/
def H1 : Prop :=
  ∃ K B M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L) (_ : ProjectivePlane P L),
      let q := ProjectivePlane.order P L
      m ≤ q ∧ q ≤ m+B ∧ ∃ A : Finset P, A.card=q ∧ ∀ l : L, (A.filter (·∈l)).card ≤ K

/-- A bounded-load q-set allows every exact truncation recorded by the
number r of complete pencil lines and the number s of further deletions. -/
def H2 : Prop :=
  ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    (q n K r s : ℕ), ProjectivePlane.order P L=q →
    ∀ A : Finset P, A.card=q → (∀ l : L, (A.filter (·∈l)).card ≤ K) → q+1<n →
    n+r*q+s=q^2+q → r ≤ q+1 → s ≤ q →
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      ∀ e∈H, e.card<n ∧ q ≤ e.card+(r+1)*(K+1)

theorem main : H1 → H2 → type_of% @Erdos665.erdos_665 := by
  classical
  rintro ⟨K,B,M,planes⟩ truncate
  let D := (2*B+4)*(K+1)
  refine ⟨(D:ℝ)+1,by positivity,?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨(M+2*B+6)^2,?_⟩
  intro n big
  let a := Nat.sqrt n
  have base : M+2*B+6 ≤ a := Nat.le_sqrt'.mpr big
  obtain ⟨P,L,mem,fp,fl,plane,lo,hi,A,sz,cap⟩ := planes (a+1) (by omega)
  let q := ProjectivePlane.order P L
  change a+1 ≤ q at lo
  change q ≤ a+1+B at hi
  have pos : 0<q := by omega
  have sqlo : a^2 ≤ n := Nat.sqrt_le' n
  have sqhi : n<(a+1)^2 := Nat.lt_succ_sqrt' n
  have nq : n<q^2 := sqhi.trans_le (Nat.pow_le_pow_left lo 2)
  have more : q+1<n := by nlinarith [Nat.mul_le_mul_right a (show 3 ≤ a by omega)]
  let d := q^2+q-n
  let r := d/q
  let s := d%q
  have div : r*q+s=d := by simpa [r,s,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div d q
  have exact_size : n+r*q+s=q^2+q := by dsimp [d] at div; omega
  have diff : q-a ≤ B+1 := by omega
  have fac : q^2-a^2 ≤ (2*(B+1))*q := by
    have e := Nat.sub_add_cancel (show a ≤ q by omega)
    have e' := Nat.sub_add_cancel (Nat.pow_le_pow_left (show a ≤ q by omega) 2)
    have bound := Nat.mul_le_mul diff (show q+a ≤ 2*q by omega)
    nlinarith [congrArg (fun u : ℕ => u*(q+a)) e]
  have rb : r ≤ 2*B+3 := by
    by_contra! bad
    have mul := Nat.mul_le_mul_right q (show 2*B+4 ≤ r by omega)
    have e := Nat.sub_add_cancel (Nat.pow_le_pow_left (show a ≤ q by omega) 2)
    nlinarith
  obtain ⟨H,design,bounds⟩ := truncate P L q n K r s rfl A sz cap more exact_size (by omega)
    (Nat.mod_lt d pos).le
  refine ⟨H,design,fun e he => ⟨(bounds e he).1,?_⟩⟩
  have add : q ≤ e.card+D := (bounds e he).2.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (by omega : r+1 ≤ 2*B+4)) _)
  have addR : (q:ℝ) ≤ (e.card:ℝ)+(D:ℝ) := by exact_mod_cast add
  have sq : Real.sqrt n < (q:ℝ) := (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast nq)
  linarith

end OMA.R_Erdos665_erdos_665_R2
