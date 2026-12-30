module

public import VertexAlgebraTools.BRST.Charge
public import VertexAlgebraTools.Constructions.SuperQuotients

import Mathlib.Tactic.Module

/-!
# The relative BRST complex and its cohomology

Let `J` be a set of basis elements of the Lie superalgebra `𝔤`. The BRST complex relative to `J` consists of the vectors
`x` with

    b_a₍₀₎x = 0   and   J^tot_a₍₀₎x = 0   for all `a ∈ J`      (`Rel`).

The first condition says that `x` does not contain the zero modes `c^a₍₋₁₎` of the ghosts `c^a`, `a ∈ J`. By the Cartan
relation the second condition is what makes the first one stable under the BRST operator `Q`. If `J` is the whole basis,
this is the complex relative to `𝔤`, that is relative to all zero modes. If `J` is empty, this is the absolute complex.
For Lie algebras this is semi-infinite cohomology: B. Feigin, Russian Math. Surveys 39:2 (1984) 155; I. B. Frenkel,
H. Garland and G. J. Zuckerman, Proc. Natl. Acad. Sci. USA 83 (1986) 8442. For the products on the cohomology see
B. H. Lian and G. J. Zuckerman, arXiv:hep-th/9211072, (2.10), and for the relative complex of a vertex algebra and the
vertex algebra structure of its cohomology T. Arakawa, arXiv:1811.01577, §3.

* `H J n` is the cohomology in the ghost number `n`: the vectors `x` of the relative complex with ghost number `n` and
  `Qx = 0` (`cocycles`) modulo the vectors `Qy`, where `y` is in the relative complex and has the ghost number `n - 1`
  (`coboundaries`). If `GhostFields.Positive` holds, the coboundaries are cocycles (`coboundaries_le_cocycles`).
* `H J 0` is a vertex superalgebra. In the ghost number zero all conditions on the cocycles say that zero modes of
  homogeneous vectors annihilate `x`, so the cocycles form a vertex subalgebra (`cocycleSubalgebra`). The operator `Q`
  is an odd derivation of all products, so the coboundaries form an ideal (`coboundaryIdeal`). `cohomologyClass` is
  the homomorphism that maps a cocycle to its class.
* For `J ⊆ J'` the complex relative to `J'` is contained in the complex relative to `J`. `inclusionH` is the induced
  homomorphism of the cohomologies in the ghost number zero.

These definitions make sense for every level. The only assumption on the currents is that their form is `-killing`.
`GhostFields.Positive` says that the energy of the ghosts is diagonalizable with the eigenvalues `0, 1, 2, …`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {I 𝕜 W : Type*} [Fintype I] [DecidableEq I]

namespace MatterCurrents

section Ring

variable [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜}
  {F : GhostFields g W} (M : MatterCurrents F) (J : Set I)

/-! ### The complex -/

/-- **The complex relative to `J`**: the vectors `x` with `b_a₍₀₎x = 0` and `J^tot_a₍₀₎x = 0` for all `a ∈ J`. They
form a vertex subalgebra. -/
def Rel : VertexSubalgebra 𝕜 W := zeroKer (F.b '' J ∪ M.tot '' J) <| by
  rintro _ (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩)
  exacts [⟨_, F.b_par a⟩, ⟨_, M.tot_par a⟩]

variable {J} in
/-- The elements of the relative complex. -/
theorem mem_Rel {x : W} : x ∈ (M.Rel J).carrier ↔
    ∀ a ∈ J, prod (𝕜 := 𝕜) 0 (F.b a) x = 0 ∧ prod (𝕜 := 𝕜) 0 (M.tot a) x = 0 := by
  rw [Rel, mem_zeroKer]
  simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_image]

/-- The cocycles of the ghost number `n`. -/
def cocycles (n : ℤ) : Submodule 𝕜 W :=
  (M.Rel J).carrier ⊓ Module.End.eigenspace F.num (n : 𝕜) ⊓ LinearMap.ker M.Q

/-- The coboundaries of the ghost number `n`: the vectors `Qy`, where `y` is in the relative complex and has the ghost
number `n - 1`. -/
def coboundaries (n : ℤ) : Submodule 𝕜 W :=
  ((M.Rel J).carrier ⊓ Module.End.eigenspace F.num ((n - 1 : ℤ) : 𝕜)).map M.Q

variable {J}

/-- The elements of the space of cocycles. -/
theorem mem_cocycles {n : ℤ} {x : W} :
    x ∈ M.cocycles J n ↔ x ∈ (M.Rel J).carrier ∧ F.num x = (n : 𝕜) • x ∧ M.Q x = 0 := by
  rw [cocycles, Submodule.mem_inf, Submodule.mem_inf, Module.End.mem_eigenspace_iff, LinearMap.mem_ker, and_assoc]

/-- The elements of the space of coboundaries. -/
theorem mem_coboundaries {n : ℤ} {x : W} :
    x ∈ M.coboundaries J n ↔ ∃ y ∈ (M.Rel J).carrier, F.num y = ((n - 1 : ℤ) : 𝕜) • y ∧ M.Q y = x := by
  simp only [coboundaries, Submodule.mem_map, Submodule.mem_inf, Module.End.mem_eigenspace_iff, and_assoc]

variable (J)

/-- **The BRST cohomology relative to `J`** in the ghost number `n`. -/
def H (n : ℤ) : Type _ := M.cocycles J n ⧸ (M.coboundaries J n).comap (M.cocycles J n).subtype

/-- The cohomology is an additive group. -/
instance (n : ℤ) : AddCommGroup (M.H J n) :=
  inferInstanceAs (AddCommGroup (M.cocycles J n ⧸ (M.coboundaries J n).comap (M.cocycles J n).subtype))

/-- The cohomology is a vector space. -/
instance (n : ℤ) : Module 𝕜 (M.H J n) :=
  inferInstanceAs (Module 𝕜 (M.cocycles J n ⧸ (M.coboundaries J n).comap (M.cocycles J n).subtype))

/-- The cohomology vanishes if every cocycle is a coboundary. -/
theorem subsingleton_H {n : ℤ} (h : M.cocycles J n ≤ M.coboundaries J n) :
    Subsingleton (M.H J n) :=
  Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun x _ => h x.2)

/-! ### The ghost number zero -/

private theorem cocycles_zero : ∃ hS, M.cocycles J 0 =
    (zeroKer (𝕜 := 𝕜) (F.b '' J ∪ M.tot '' J ∪ {F.numState, M.q}) hS).carrier := by
  refine ⟨?_, ?_⟩
  · rintro _ ((⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) | rfl | rfl)
    exacts [⟨_, F.b_par a⟩, ⟨_, M.tot_par a⟩, ⟨_, F.numState_even⟩, ⟨_, M.q_par⟩]
  · ext x
    rw [mem_cocycles, mem_Rel, mem_zeroKer, Int.cast_zero, zero_smul, GhostFields.num, LinearMap.neg_apply, neg_eq_zero]
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, or_imp, forall_and, Set.forall_mem_image,
      forall_eq, Q]

/-- **The cocycles of the ghost number zero form a vertex subalgebra.** -/
def cocycleSubalgebra : VertexSubalgebra 𝕜 W where
  carrier := M.cocycles J 0
  proj_mem' p _ hx := by obtain ⟨hS, h⟩ := M.cocycles_zero J; rw [h] at hx ⊢; exact (zeroKer _ hS).proj_mem' p hx
  vac_mem' := by obtain ⟨hS, h⟩ := M.cocycles_zero J; rw [h]; exact (zeroKer _ hS).vac_mem'
  T_mem' hx := by obtain ⟨hS, h⟩ := M.cocycles_zero J; rw [h] at hx ⊢; exact (zeroKer _ hS).T_mem' hx
  prod_mem' n _ _ hx hy := by
    obtain ⟨hS, h⟩ := M.cocycles_zero J; rw [h] at hx hy ⊢; exact (zeroKer _ hS).prod_mem' n hx hy

private theorem num_proj (q : Parity) (x : W) : F.num (proj (𝕜 := 𝕜) q x) = proj (𝕜 := 𝕜) q (F.num x) := by
  rw [GhostFields.num, LinearMap.neg_apply, LinearMap.neg_apply, zeroMode_proj F.numState_even, Parity.even_add,
    map_neg]

/-- **The coboundaries of the ghost number zero form an ideal** in the algebra of the cocycles. -/
def coboundaryIdeal : SuperIdeal 𝕜 (M.cocycleSubalgebra J).carrier where
  carrier := (M.coboundaries J 0).comap (M.cocycles J 0).subtype
  proj_mem p x hx := by
    obtain ⟨y, hy, hn, hyx⟩ := M.mem_coboundaries.mp hx
    refine M.mem_coboundaries.mpr
      ⟨proj (𝕜 := 𝕜) (Parity.odd + p) y, (M.Rel J).proj_mem' _ hy, by rw [num_proj, hn, map_smul], ?_⟩
    rw [Q, zeroMode_proj M.q_par, show prod (𝕜 := 𝕜) 0 M.q y = x.1 from hyx, ← Parity.add_assoc, Parity.odd_add_odd,
      Parity.even_add]
    rfl
  left n a x hx := by
    -- `Q(a'₍ₙ₎y) = a₍ₙ₎Qy` for `a' = a₀ - a₁`, where `a₀`, `a₁` are the even and the odd part of `a`
    obtain ⟨y, hy, hn, hyx⟩ := M.mem_coboundaries.mp hx
    obtain ⟨ha, han, haq⟩ := M.mem_cocycles.mp a.2
    refine M.mem_coboundaries.mpr ⟨prod (𝕜 := 𝕜) n (proj (𝕜 := 𝕜) Parity.even a.1 - proj (𝕜 := 𝕜) Parity.odd a.1) y,
      (M.Rel J).prod_mem' n (sub_mem ((M.Rel J).proj_mem' _ ha) ((M.Rel J).proj_mem' _ ha)) hy, ?_, ?_⟩
    · rw [F.num_prod, map_sub, num_proj, num_proj, han, hn]
      simp only [Int.cast_zero, zero_smul, map_zero, sub_zero, LinearMap.zero_apply, zero_add, map_smul]
    · have h : ∀ q, prod (𝕜 := 𝕜) 0 M.q (proj (𝕜 := 𝕜) q a.1) = 0 := fun q => by
        rw [zeroMode_proj M.q_par, show prod (𝕜 := 𝕜) 0 M.q a.1 = 0 from haq, map_zero]
      change prod (𝕜 := 𝕜) 0 M.q _ = prod (𝕜 := 𝕜) n a.1 x.1
      rw [map_sub, LinearMap.sub_apply, map_sub, prod_zero_deriv (𝕜 := 𝕜) y n M.q_par (proj_self _ a.1),
        prod_zero_deriv (𝕜 := 𝕜) y n M.q_par (proj_self _ a.1), h, h, show prod (𝕜 := 𝕜) 0 M.q y = x.1 from hyx,
        map_zero, LinearMap.zero_apply, zero_add, zero_add, Parity.koszulSign_even_right, Parity.koszulSign_odd_odd,
        one_smul, neg_smul, one_smul, sub_neg_eq_add, ← LinearMap.add_apply, ← map_add, proj_add]
  right n a x hx := by
    obtain ⟨y, hy, hn, hyx⟩ := M.mem_coboundaries.mp hx
    obtain ⟨ha, han, haq⟩ := M.mem_cocycles.mp a.2
    refine M.mem_coboundaries.mpr ⟨prod (𝕜 := 𝕜) n y a.1, (M.Rel J).prod_mem' n hy ha, ?_, ?_⟩
    · rw [F.num_prod, han, hn]
      simp only [Int.cast_zero, zero_smul, map_zero, add_zero, map_smul, LinearMap.smul_apply]
    · change prod (𝕜 := 𝕜) 0 M.q _ = prod (𝕜 := 𝕜) n x.1 a.1
      rw [odd_deriv M.q_par, show prod (𝕜 := 𝕜) 0 M.q a.1 = 0 from haq, map_zero, add_zero,
        show prod (𝕜 := 𝕜) 0 M.q y = x.1 from hyx]

/-- **The cohomology in the ghost number zero is a vertex superalgebra.** The products are those of the cocycles. -/
instance : VertexSuperAlgebra 𝕜 (M.H J 0) := (M.coboundaryIdeal J).quotient

/-- The homomorphism that maps a cocycle of the ghost number zero to its class. -/
def cohomologyClass : VertexAlgHom 𝕜 (M.cocycleSubalgebra J).carrier (M.H J 0) where
  toLinearMap := (M.coboundaryIdeal J).carrier.mkQ
  map_proj' _ _ := rfl
  map_vac' := rfl
  map_T' _ := rfl
  map_prod' _ _ _ := rfl

/-- Every class has a representative. -/
theorem cohomologyClass_surjective : Function.Surjective (M.cohomologyClass J) :=
  (M.coboundaryIdeal J).carrier.mkQ_surjective

/-- The class of a cocycle is zero if and only if the cocycle is a coboundary. -/
theorem cohomologyClass_eq_zero {x : (M.cocycleSubalgebra J).carrier} :
    M.cohomologyClass J x = 0 ↔ x.1 ∈ M.coboundaries J 0 := Submodule.Quotient.mk_eq_zero _

/-! ### Different sets of zero modes -/

variable {J} {J' : Set I} (h : J ⊆ J')

include h in
/-- The complex relative to `J'` is contained in the complex relative to a smaller set `J`. -/
private theorem Rel_anti : (M.Rel J').carrier ≤ (M.Rel J).carrier := fun _ hx =>
  M.mem_Rel.mpr fun a ha => M.mem_Rel.mp hx a (h ha)

include h in
/-- The cocycles relative to `J'` are cocycles relative to a smaller set `J`. -/
theorem cocycles_anti (n : ℤ) : M.cocycles J' n ≤ M.cocycles J n :=
  inf_le_inf_right _ (inf_le_inf_right _ (M.Rel_anti h))

include h in
/-- The coboundaries relative to `J'` are coboundaries relative to a smaller set `J`. -/
theorem coboundaries_anti (n : ℤ) : M.coboundaries J' n ≤ M.coboundaries J n :=
  Submodule.map_mono (inf_le_inf_right _ (M.Rel_anti h))

/-- **The natural homomorphism** from the cohomology relative to `J'` to the cohomology relative to a smaller set `J`
in the ghost number zero. It is induced by the inclusion of the complexes. -/
def inclusionH : VertexAlgHom 𝕜 (M.H J' 0) (M.H J 0) where
  toLinearMap := Submodule.mapQ _ _ (Submodule.inclusion (M.cocycles_anti h 0)) fun _ hx => M.coboundaries_anti h 0 hx
  map_proj' _ := by rintro ⟨x⟩; rfl
  map_vac' := rfl
  map_T' := by rintro ⟨x⟩; rfl
  map_prod' _ := by rintro ⟨x⟩ ⟨y⟩; rfl

end Ring

section Field

variable [Field 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜}
  {F : GhostFields g W} (M : MatterCurrents F) (hF : F.Positive) {J : Set I}

include hF

/-- The BRST operator maps the relative complex to itself, if the ghosts satisfy `GhostFields.Positive`. -/
theorem Q_mem_Rel {x : W} (hx : x ∈ (M.Rel J).carrier) : M.Q x ∈ (M.Rel J).carrier := by
  rw [mem_Rel] at hx ⊢
  refine fun a ha => ⟨?_, ?_⟩
  · rw [M.cartan, (hx a ha).1, (hx a ha).2, map_zero, smul_zero, neg_zero, add_zero]
  · rw [M.tot_Q hF, (hx a ha).2, map_zero, smul_zero]

/-- The coboundaries are cocycles, if the energy of the ghosts is diagonalizable with the eigenvalues `0, 1, 2, …`. -/
theorem coboundaries_le_cocycles (n : ℤ) : M.coboundaries J n ≤ M.cocycles J n := by
  intro x hx
  obtain ⟨y, hy, hn, rfl⟩ := M.mem_coboundaries.mp hx
  refine M.mem_cocycles.mpr ⟨M.Q_mem_Rel hF hy, ?_, M.Q_sq hF y⟩
  rw [M.num_Q, hn, map_smul]
  push_cast
  module

end Field

end MatterCurrents

end VertexAlgebraTools
