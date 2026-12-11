/-
Copyright (c) 2026 Kim Spar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Spar
-/
module

public import Mathlib.Tactic

/-!
# Lagrange’s Theorem and Its Consequences

In this file we introduce our own definition of left cosets and prove Lagrange's Theorem.
We then use it to prove some facts about groups of prime order.

## Main Results

- `leftCoset`: Definition of a left coset,
- `allLeftCosets`: Definition of the set of all left cosets,
- `cos_eq_or_disj`: Two cosets are either equal or disjoint,
- `cos_same_card`: Every coset has the same cardinality as the subgroup,
- `lagrange_raw`: Lagrange's Theorem with allLeftCosets (|G| = |U| * |allLeftCosets U|),
- `classic_lagrange`: Lagrange's Theorem with the quotient group (|G| = |U| * |G ⧸ U|),
- `lagrange_dvd`: The order of a subgroup divides the order of the group,
- `prime_card_cyclic`: Every group of prime order is cyclic,
- `prime_card_simple`: Every group of prime order is simple,
- `prime_card_num_gen`: A group of prime order p has p - 1 generators.

## Notation

- `G` : G is always a group .
- `U` : U is always a subgroup of G.

## References

See `Elementare Algebra und Zahlentheorie`, by Stroth, Gernot and Waldecker, Rebecca,
isbn: 978-3-031-39770-7 for the proof we are following here.
-/


variable {G : Type*} [Group G]

/-- **leftCoset**. Definition of a left coset of a subgroup `U`, and representative x. -/
def leftCoset (U : Subgroup G) (x : G) : Set G := {g : G | ∃ u : U, g = x * (u : G)}

/-- **mem_cos_iff**. Unfolds definition of leftCosets. -/
theorem mem_cos_iff (U : Subgroup G) (x g : G) : g ∈ leftCoset U x ↔ ∃ u : U, g = x * u := by
  rfl

/-- **triv_cos_eq_sub**. The trivial coset 1 U is the subgroup U itself. -/
theorem triv_cos_eq_sub (U : Subgroup G) : leftCoset U 1 = U := by
  ext a
  constructor
  · rw[mem_cos_iff]
    intro f
    rcases f with ⟨ u , hu ⟩
    rw[hu, one_mul]
    exact u.2
  · intro b
    use ⟨a, b⟩
    rw[one_mul]

/-- **elem_mem_own_cos**. An element x is part of its own coset xU. -/
theorem elem_mem_own_cos (U : Subgroup G) (x : G) : x ∈ leftCoset U x := by
  rw [mem_cos_iff]
  use 1
  simp [OneMemClass.coe_one, mul_one] --simp?

/-- **elem_mem_cos**. Every element is contained in at least one coset. -/
theorem elem_mem_cos (U : Subgroup G) : ∀ x : G, ∃ y : G, x ∈ leftCoset U y := by
  intro x
  use x
  exact elem_mem_own_cos U x

/-- **cos_sub_cos**. A coset of xU is contained in yU, if there exists an u such that x=y*u. -/
theorem cos_sub_cos {U : Subgroup G} {x y : G} (u : U) (h : x = y * u) :
    leftCoset U x ⊆ leftCoset U y := by
  intro g h_g
  rw[mem_cos_iff]
  rw[mem_cos_iff] at h_g
  rcases h_g with ⟨u1, xu⟩
  use u * u1
  rw[xu, h]
  rw[mul_assoc]
  simp [Subgroup.coe_mul]

/-- **cos_sub_if_common**. If two cosets share at least one element, one is subset of the other. -/
theorem cos_sub_if_common {x y z : G} {U : Subgroup G} (hzx : z ∈ leftCoset U x)
    (hzy : z ∈ leftCoset U y) : leftCoset U x ⊆ leftCoset U y := by
  rw [mem_cos_iff] at hzx hzy
  rcases hzx with ⟨u1, hu1⟩
  rcases hzy with ⟨u2, hu2⟩
  rw[hu1] at hu2
  have h : x = y * (u2 * u1⁻¹) := by
    rw[← mul_assoc, ← hu2, mul_assoc]
    rw [InvMemClass.coe_inv, mul_inv_cancel (u1 : G), mul_one]
  exact cos_sub_cos (u2 * u1⁻¹) h

/-- **cos_eq_if_common**. If two cosets share at least one element, they are equal. -/
theorem cos_eq_if_common {x y : G} (z : G) {U : Subgroup G} (hzx : z ∈ leftCoset U x)
    (hzy : z ∈ leftCoset U y) : leftCoset U x = leftCoset U y := by
  ext g
  constructor
  · intro g_x
    exact cos_sub_if_common hzx hzy g_x
  · intro g_y
    exact cos_sub_if_common hzy hzx g_y

/-- **cos_eq_if_common2**. If two cosets are not disjoint, they are equal. -/
theorem cos_eq_if_common2 {x y : G} {U : Subgroup G} (h : (leftCoset U x) ∩ (leftCoset U y) ≠ ∅) :
    (leftCoset U x) = (leftCoset U y) := by
  rw[← Set.nonempty_iff_ne_empty] at h
  rcases h with ⟨z, z_xU,z_yU⟩
  exact cos_eq_if_common z z_xU z_yU

/-- **uneq_cos_disj**. If two cosets are unequal, they are disjoint. -/
theorem uneq_cos_disj {x y : G} {U : Subgroup G} (h : (leftCoset U x) ≠ (leftCoset U y)) :
    (leftCoset U x) ∩ (leftCoset U y) = ∅ := by
  by_contra d
  apply h
  exact cos_eq_if_common2 d


/-- **cos_eq_or_disj**. Two cosets are either equal OR disjoint. -/
theorem cos_eq_or_disj (x y : G) (U : Subgroup G) : (leftCoset U x) = (leftCoset U y)
    ∨ (leftCoset U x) ∩  (leftCoset U y) = ∅ := by
  by_cases hP : (leftCoset U x) = (leftCoset U y)
  · left
    exact hP
  · right
    exact uneq_cos_disj hP

/-- **mem_cos_iff_mem_sub**. Membership coset helper: x ∈ yU ↔ y⁻¹x ∈ U. -/
theorem mem_cos_iff_mem_sub {U : Subgroup G} {x y : G} : x ∈ leftCoset U y ↔ y⁻¹ * x ∈ U := by
  constructor
  · intro x_uy
    rw [mem_cos_iff] at x_uy
    rcases x_uy with ⟨ u, hu ⟩
    rw[hu, ← mul_assoc, inv_mul_cancel, one_mul]
    exact u.2
  · intro x_uy
    use ⟨ y⁻¹ * x, x_uy ⟩
    simp [mul_inv_cancel_left] --simp?

/-- **cos_eq_iff_mem_sub**. Membership coset helper: xU = yU ↔ x⁻¹y ∈ U. -/
theorem cos_eq_iff_mem_sub {U : Subgroup G} {x y : G} : leftCoset U x = leftCoset U y
    ↔ x⁻¹ * y ∈ U := by
  constructor
  · intro h
    rw[← mem_cos_iff_mem_sub,h]
    exact elem_mem_own_cos U y
  · intro h
    apply cos_eq_if_common y
    · exact mem_cos_iff_mem_sub.mpr h
    · exact elem_mem_own_cos U y

/-- **cos_same_card**. A coset xU has the same cardinality as the subgroup U. -/
theorem cos_same_card (U : Subgroup G) (x : G) : Nat.card U = Nat.card (leftCoset U x) := by
  let f : U → leftCoset U x := fun u ↦  ⟨ x * (u : G), by use u ⟩ --AI help
  have f_bij : Function.Bijective f := by
    constructor
    · intro a b fafb
      have h : f a  = x * a := by
        rfl
      have h2 : f b  = x * b  := by
        rfl
      rw[fafb] at h
      rw [h] at h2
      rw[mul_left_cancel_iff] at h2
      exact Subtype.ext h2
    · intro b
      rcases b with ⟨ t1,t2,ht2⟩
      use t2
      exact SetCoe.ext (id (Eq.symm ht2)) --exact?
  exact Nat.card_eq_of_bijective f f_bij --exact?



/-- **allLeftCosets**. Definition of all left cosets of a subgroup `U`, as a set of sets. -/
def allLeftCosets (U : Subgroup G) : Set (Set G) := {C | ∃ x : G, C = leftCoset U x}

/-- **cos_mem_allcos**. A coset of U with rep. x is contained in the set of all cosets of U. -/
theorem cos_mem_allcos (U : Subgroup G) (x : G) : leftCoset U x ∈ allLeftCosets U := by
  rw[allLeftCosets]
  use x

/-- **cos_ex_rep**. Every coset has a representative. -/
theorem cos_ex_rep (U : Subgroup G) (xU : allLeftCosets U) : ∃ x : G, xU = leftCoset U x := by
  exact xU.2

/-- **cos_ex_rep2**. 2ndVERSION: Every coset has a representative. -/
theorem cos_ex_rep2 (U : Subgroup G) : ∀ xU ∈  allLeftCosets U, ∃ x : G, xU = leftCoset U x := by
  intro xU h_xU
  exact cos_ex_rep U ⟨xU, h_xU⟩

/-- **uneq_cos_mem_allcos_disj**. 2ndVERSION: If two cosets are unequal, they are disjoint. -/
theorem uneq_cos_mem_allcos_disj {U : Subgroup G} {xU yU : Set G} (h_xU : xU ∈ allLeftCosets U)
    (h_yU : yU ∈ allLeftCosets U) (hdist : xU ≠ yU) : xU ∩ yU = ∅ := by
  rcases h_xU with ⟨x, hx⟩
  rcases h_yU with ⟨y, hy⟩
  rw[hx,hy] at hdist
  rw[hx,hy]
  exact uneq_cos_disj hdist

/-- **elem_mem_cos_mem_allcos**. 2ndVERSION: Every group element is in at least one coset. -/
theorem elem_mem_cos_mem_allcos (U : Subgroup G) : ∀ x : G, ∃ yU ∈ allLeftCosets U, x ∈ yU := by
  intro x
  use leftCoset U x
  constructor
  · exact cos_mem_allcos U x
  · exact elem_mem_own_cos U x



/-- **lagrange_raw**. Lagrange's theorem stated as a version with `allLeftCosets`. -/
theorem lagrange_raw (U : Subgroup G) : Nat.card G = Nat.card U * Nat.card (allLeftCosets U) := by
  choose fun_rep h_rep using cos_ex_rep U --AI help
  let f : allLeftCosets U × U → G := fun p ↦ fun_rep p.1 * (p.2 : G) --AI help
  suffices hP : Function.Bijective f by
    rw[← Nat.card_eq_of_bijective f hP]
    simp only [Nat.card_prod, Nat.card_coe_set_eq] --simp?
    rw [mul_comm]
  constructor
  · intro xU1u1 xU2u2 image_equ
    have h : fun_rep xU1u1.1 * (xU1u1.2 : G) = fun_rep xU2u2.1 * (xU2u2.2 : G) := by
      exact image_equ
    suffices prod_first : xU1u1.1 = xU2u2.1 by
      rw [prod_first] at h
      rw [mul_left_cancel_iff] at h
      apply Prod.ext
      · exact prod_first
      · exact Subtype.ext h
    apply SetCoe.ext
    rw [h_rep xU1u1.1, h_rep xU2u2.1]
    apply cos_eq_if_common (fun_rep xU1u1.1 * (xU1u1.2 : G))
    · use xU1u1.2
    · rw [h]
      use xU2u2.2
  · intro g
    let gU : allLeftCosets U := ⟨leftCoset U g, cos_mem_allcos U g⟩
    have hg : g ∈ leftCoset U (fun_rep gU) := by
      rw [← h_rep gU]
      exact elem_mem_own_cos U g
    rcases hg with ⟨u, hu⟩
    use (gU, u)
    rw [hu]

#print axioms lagrange_raw

/-- **lagrange_dvd**. Subgroup divides group order. -/
theorem lagrange_dvd (U : Subgroup G) : Nat.card U ∣ Nat.card G := by
  use Nat.card (allLeftCosets U)
  exact lagrange_raw U

/-- **card_quot_eq_allcos**. The quotient group G⧸U has the same cardinality as allLeftCosets U. -/
theorem card_quot_eq_allcos (U : Subgroup G) : Nat.card (G ⧸ U) = Nat.card (allLeftCosets U) := by
  choose fun_rep h_rep using cos_ex_rep U
  let f : allLeftCosets U  → G ⧸ U := fun xU ↦ (fun_rep xU : G ⧸ U)
  suffices hP : Function.Bijective f by
    rw[← Nat.card_eq_of_bijective f hP]
  constructor
  · intro xU1 xU2 image_equ
    have h : (fun_rep xU1 : G ⧸ U)= (fun_rep xU2 : G ⧸ U):= by
      exact image_equ
    rw [QuotientGroup.eq] at h
    apply SetCoe.ext
    rw [h_rep xU1, h_rep xU2]
    exact cos_eq_iff_mem_sub.mpr h
  · intro g
    rcases QuotientGroup.mk_surjective g with ⟨g1, hg1⟩
    let xU : allLeftCosets U := ⟨leftCoset U g1, cos_mem_allcos U g1⟩
    have hg : g1 ∈ leftCoset U (fun_rep xU) := by
      rw [← h_rep xU]
      exact elem_mem_own_cos U g1
    use xU
    rw [← hg1]
    rw [QuotientGroup.eq]
    exact mem_cos_iff_mem_sub.mp hg

/-- **classic_lagrange**. Lagrange's theorem | G | = | U | * | G ⧸ U |. -/
theorem classic_lagrange (U : Subgroup G) : Nat.card G = Nat.card U * Nat.card (G ⧸ U) := by
  rw [card_quot_eq_allcos U]
  exact lagrange_raw U

/-- **card_elem_dvd_card_group**. The order of the subgroup generated by g divides the group. -/
theorem card_elem_dvd_card_group (g : G) : Nat.card (Subgroup.zpowers g) ∣ Nat.card G := by
  exact lagrange_dvd (Subgroup.zpowers g)



section Primes
variable {p : ℕ}

omit [Group G] in
/-- **prime_card_nontrivial**. Groups of prime order are finite. -/
theorem prim_card_finite (h_prime : Nat.Prime p) (h_card : Nat.card G = p) : Finite G := by
  apply Nat.finite_of_card_ne_zero
  rw[h_card]
  exact Nat.Prime.ne_zero h_prime --exact?

omit [Group G] in
/-- **prime_card_nontrivial**. Groups of prime order are not the trivial group. -/
theorem prime_card_nontrivial (h_prime : Nat.Prime p) (h_card : Nat.card G = p) :
    Nontrivial G := by
  letI : Finite G := prim_card_finite h_prime h_card
  have h2mincard : 1 < Nat.card G := by
    rw [h_card]
    exact h_prime.one_lt
  exact Finite.one_lt_card_iff_nontrivial.mp h2mincard --exact?

/-- **subgroup_prime_card**. Every subgroup of a group of prime order G is trivial or G. -/
theorem subgroup_prime_card (h_prime : Nat.Prime p) (h_card : Nat.card G = p)
    (U : Subgroup G) : Nat.card U = 1 ∨  Nat.card U = p := by
  have hdvd : Nat.card U ∣ p:= by
    rw[← h_card]
    exact lagrange_dvd U
  exact  h_prime.eq_one_or_self_of_dvd (Nat.card U) hdvd

/-- **subgroup_prime_top_or_bottom**. Every subgroup of a group G of prime order is trivial or G. -/
theorem subgroup_prime_top_or_bottom (h_prime : Nat.Prime p) (h_card : Nat.card G = p)
    (U : Subgroup G) :  U = ⊥ ∨ U = ⊤ := by
  letI : Finite G := prim_card_finite h_prime h_card
  rcases subgroup_prime_card h_prime h_card U with h_pri | h_triv
  · left
    apply Subgroup.eq_bot_of_card_eq
    exact h_pri
  · right
    rw[← Subgroup.card_eq_iff_eq_top, h_card, h_triv]

/-- **prime_card_gen_non_id**. Every non trivial element generats the whole group. -/
theorem prime_card_gen_non_id (h_prime : Nat.Prime p) (h_card : Nat.card G = p) (x : G) (hx : x ≠ 1) :
    Subgroup.zpowers x = ⊤ := by
  rcases subgroup_prime_top_or_bottom h_prime h_card (Subgroup.zpowers x) with h | h
  · by_contra d
    apply hx
    rw [← Subgroup.zpowers_eq_bot]
    exact h
  · exact h

/-- **prime_card_cyclic**. Every group of prime order is cyclic. -/
theorem prime_card_cyclic (h_prime : Nat.Prime p) (h_card : Nat.card G = p) :
    IsCyclic G := by
  have hnt : Nontrivial G := by
    exact prime_card_nontrivial h_prime h_card
  rcases exists_ne (1 : G) with ⟨g, hg1⟩
  rw [isCyclic_iff_exists_zpowers_eq_top]
  use g
  exact prime_card_gen_non_id h_prime h_card g hg1

/-- **prime_card_num_gen**. Groups of prime order p have p-1 generators. -/
theorem prime_card_num_gen (h_prime : Nat.Prime p) (h_card : Nat.card G = p) :
    Nat.card {x : G | Subgroup.zpowers x = ⊤} = p - 1 := by
  have hnt : Nontrivial G := prime_card_nontrivial h_prime h_card
  suffices sett : {g : G | Subgroup.zpowers g = ⊤} = Set.univ \ {(1 : G)} by
    rw[sett]
    simp only [Nat.card_coe_set_eq, Set.mem_univ, Set.ncard_sdiff_singleton_of_mem, Set.ncard_univ]
    --simp?
    rw[h_card]
  ext x
  constructor
  · intro hx
    rw [Set.mem_sdiff]
    constructor
    · exact Set.mem_univ x --exact?
    · by_contra d
      rw[Set.mem_singleton_iff] at d
      rw[Set.mem_setOf_eq, d, Subgroup.zpowers_one_eq_bot] at hx
      exact bot_ne_top hx
  · intro hx
    rw [Set.mem_sdiff] at hx
    rcases hx with ⟨ _, hx2 ⟩
    rw[Set.mem_singleton_iff] at hx2
    exact prime_card_gen_non_id h_prime h_card x hx2

/-- **prime_card_simple**. Groups of prime order are simple. -/
theorem prime_card_simple (h_prime : Nat.Prime p) (h_card : Nat.card G = p) :
    IsSimpleGroup G := by
  rw[isSimpleGroup_iff]
  constructor
  · exact prime_card_nontrivial h_prime h_card
  · intro U hUN
    exact subgroup_prime_top_or_bottom h_prime h_card U

end Primes
