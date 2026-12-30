module

public import VertexAlgebraTools.Modules.SignOperators
public import VertexAlgebraTools.BRST.RelativeCohomology

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Module

/-!
# The cohomology of a module over a BRST complex

Let `W` be the vertex superalgebra of a BRST complex, with ghosts, matter currents and the BRST vector `q`
(`MatterCurrents`), and let `Q = q₍₀₎`. In the ghost number zero the cohomology of `W` is a vertex superalgebra `H`. Let
`X` be a module over `W` (`VertexSuperModule`). The zero mode of `q` on `X` is the BRST operator of the module, and its
cohomology is a module over `H`. Examples of `X` are the spectral flow of a module of the form `V ⊗ ghosts`, and a
tensor product of modules over the factors of the complex (`MultiplicitySpaces.ModuleReduction`). In general the
elements of `W` do not act on `X` by products in a vertex superalgebra that contains `X`. For subspaces of a vertex
superalgebra, on which `W` acts in this way, the cohomology is defined in `BRST.SubspaceCohomology` and
`BRST.ModuleStructure`.

* `ComplexModule`: a module `X` over the vertex superalgebra of a BRST complex with an operator of the ghost number and
  with a subspace (`carrier`) that is stable under all modes. The ghost number is part of the data, because the action
  does not determine it. For example, one can add a constant.
* `ComplexModule.H J n`: **the cohomology of the subspace** relative to a set `J` of zero modes, in the ghost number
  `n ∈ ℤ`: the vectors `x` of the relative complex (`Rel`) with the ghost number `n` and `Qx = 0` (`cocycles`), modulo
  the vectors `Qy`, where `y` belongs to the relative complex and has the ghost number `n - 1` (`coboundaries`).
* `ComplexModule.Q_sq`, `ComplexModule.coboundaries_le_cocycles`: `Q² = 0`, and the coboundaries are cocycles. It is
  assumed that the energy of the ghosts is diagonalizable on `W` with the eigenvalues `0, 1, 2, …`
  (`GhostFields.Positive`).
* `ComplexModule.moduleH`: **the cohomology `H J n` is a module over the vertex superalgebra `H`**, for every `n`. The
  action is `[u]₍ₘ₎[x] = [u₍ₘ₎x]` (`moduleH_act`).
* `ComplexModule.signH`: **the sign operator of the cohomology.** Let `σ` be a sign operator of the module `X`
  (`ModuleSign`) that preserves the complex and commutes with the operator of the ghost number. Then `[x] ↦ [σ(x)]` is a
  sign operator of the cohomology as a module over the cohomology algebra.

*Proofs.* Let `u` be a cocycle of the ghost number zero. Because the zero mode of `q` is an odd derivation
(`VertexSuperModule.zero_act`), the modes `u₍ₘ₎` map cocycles to cocycles and coboundaries to coboundaries. If `u = Qy`
is a coboundary, then `u₍ₘ₎x = Q(y₍ₘ₎x)` for every cocycle `x`, so `u` acts by zero on the cohomology. The operator `σ`
anticommutes with the BRST operator, because the BRST vector is odd. So it maps cocycles to cocycles and coboundaries to
coboundaries.

*Source.* For Drinfeld–Sokolov reductions this construction is in V. Kac, S.-S. Roan and M. Wakimoto,
arXiv:math-ph/0302015, §2.5.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open Module.End (eigenspace mem_eigenspace_iff)

/-! ### Modules over a BRST complex -/

variable {I 𝕜 W : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W]
  [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜} {F : GhostFields g W}

/-- **A module over the vertex superalgebra `W` of a BRST complex** with an operator of the ghost number and with a
subspace that is stable under the modes of all elements of `W`. The subspace is the complex. The elements of the ghost
number `n` are the eigenvectors of the operator for the eigenvalue `n`. Usually the complex is the sum of these
eigenspaces for all integers `n`, but this is not needed for the definitions. -/
structure ComplexModule (M : MatterCurrents F) (X : Type*) [AddCommGroup X] [Module 𝕜 X] where
  /-- The action of the vertex superalgebra `W`. -/
  mod : VertexSuperModule 𝕜 W X
  /-- The operator of the ghost number. -/
  num : Module.End 𝕜 X
  /-- The ghost numbers add up in the products `u₍ₘ₎x`. -/
  num_act : ∀ (m : ℤ) (u : W) (x : X), num (mod.act m u x) = mod.act m (F.num u) x + mod.act m u (num x)
  /-- The complex, a subspace of `X`. -/
  carrier : Submodule 𝕜 X
  /-- The subspace is stable under all modes. -/
  act_mem : ∀ (m : ℤ) (u : W), ∀ x ∈ carrier, mod.act m u x ∈ carrier

namespace ComplexModule

variable {M : MatterCurrents F} {X : Type*} [AddCommGroup X] [Module 𝕜 X] (C : ComplexModule M X)

/-- **The BRST operator of the module**: the zero mode of the BRST vector. -/
def Q : Module.End 𝕜 X := C.mod.act 0 M.q

/-- **The BRST operator is an odd derivation**: `Q(u₍ₘ₎x) = (Qu)₍ₘ₎x + (-1)^{|u|} u₍ₘ₎Qx`. -/
theorem Q_act {r : Parity} {u : W} (hu : proj (𝕜 := 𝕜) r u = u) (m : ℤ) (x : X) : C.Q (C.mod.act m u x) =
    C.mod.act m (M.Q u) x + Parity.koszulSign 𝕜 Parity.odd r • C.mod.act m u (C.Q x) := C.mod.zero_act M.q_par hu m x

variable (J : Set I) (n : ℤ)

/-- **The complex relative to `J`**: the elements `x` of the complex with `b_a₍₀₎x = 0` and `J^tot_a₍₀₎x = 0` for all
`a ∈ J`. For the empty set `J` this is the whole complex. -/
def Rel : Submodule 𝕜 X :=
  C.carrier ⊓ ⨅ a ∈ J, LinearMap.ker (C.mod.act 0 (F.b a)) ⊓ LinearMap.ker (C.mod.act 0 (M.tot a))

variable {J} in
/-- The elements of the relative complex. -/
theorem mem_Rel {x : X} : x ∈ C.Rel J ↔
    x ∈ C.carrier ∧ ∀ a ∈ J, C.mod.act 0 (F.b a) x = 0 ∧ C.mod.act 0 (M.tot a) x = 0 := by
  simp only [Rel, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The complex relative to the empty set is the whole complex. -/
theorem mem_Rel_empty {x : X} : x ∈ C.Rel ∅ ↔ x ∈ C.carrier := by
  rw [mem_Rel]; exact and_iff_left fun a ha => absurd ha (Set.notMem_empty a)

/-- The cocycles of the ghost number `n`. -/
def cocycles : Submodule 𝕜 X := C.Rel J ⊓ eigenspace C.num (n : 𝕜) ⊓ LinearMap.ker C.Q

/-- The coboundaries of the ghost number `n`: the vectors `Qy`, where `y` belongs to the relative complex and has the
ghost number `n - 1`. -/
def coboundaries : Submodule 𝕜 X := (C.Rel J ⊓ eigenspace C.num ((n - 1 : ℤ) : 𝕜)).map C.Q

variable {J n}

/-- The elements of the space of cocycles. -/
theorem mem_cocycles {x : X} : x ∈ C.cocycles J n ↔ x ∈ C.Rel J ∧ C.num x = (n : 𝕜) • x ∧ C.Q x = 0 := by
  simp only [cocycles, Submodule.mem_inf, mem_eigenspace_iff, LinearMap.mem_ker, and_assoc]

/-- The elements of the space of coboundaries. -/
theorem mem_coboundaries {x : X} :
    x ∈ C.coboundaries J n ↔ ∃ y ∈ C.Rel J, C.num y = ((n - 1 : ℤ) : 𝕜) • y ∧ C.Q y = x := by
  simp only [coboundaries, Submodule.mem_map, Submodule.mem_inf, mem_eigenspace_iff, and_assoc]

variable (J n)

/-- **The cohomology of a module over a BRST complex** relative to `J`, in the ghost number `n`. -/
def H : Type _ := C.cocycles J n ⧸ (C.coboundaries J n).comap (C.cocycles J n).subtype

/-- The cohomology is an additive group. -/
instance : AddCommGroup (C.H J n) :=
  inferInstanceAs (AddCommGroup (C.cocycles J n ⧸ (C.coboundaries J n).comap (C.cocycles J n).subtype))

/-- The cohomology is a vector space. -/
instance : Module 𝕜 (C.H J n) :=
  inferInstanceAs (Module 𝕜 (C.cocycles J n ⧸ (C.coboundaries J n).comap (C.cocycles J n).subtype))

/-- The linear map that maps a cocycle to its class. -/
def cls : C.cocycles J n →ₗ[𝕜] C.H J n := ((C.coboundaries J n).comap (C.cocycles J n).subtype).mkQ

/-- Every class has a representative. -/
theorem cls_surjective : Function.Surjective (C.cls J n) := Submodule.mkQ_surjective _

variable {J n}

/-- The class of a cocycle is zero if and only if the cocycle is a coboundary. -/
theorem cls_eq_zero {x : C.cocycles J n} : C.cls J n x = 0 ↔ x.1 ∈ C.coboundaries J n :=
  Submodule.Quotient.mk_eq_zero _

/-- The classes of two cocycles agree if and only if the difference of the cocycles is a coboundary. -/
theorem cls_eq_iff {x y : C.cocycles J n} : C.cls J n x = C.cls J n y ↔ x.1 - y.1 ∈ C.coboundaries J n := by
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero]; rfl

/-- The cohomology vanishes if every cocycle is a coboundary. -/
theorem subsingleton_H (h : C.cocycles J n ≤ C.coboundaries J n) : Subsingleton (C.H J n) :=
  Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun x _ => h x.2)

/-! ### Coboundaries are cocycles -/

/-- **The BRST operator raises the ghost number by one.** -/
theorem num_Q (x : X) : C.num (C.Q x) = C.Q (C.num x) + C.Q x := by
  rw [Q, C.num_act, M.num_q, add_comm]

/-- The BRST operator preserves the complex. -/
theorem Q_mem {x : X} (hx : x ∈ C.carrier) : C.Q x ∈ C.carrier := C.act_mem 0 M.q x hx

section Field

variable {I K W : Type*} [Fintype I] [DecidableEq I] [Field K] [Algebra ℚ K] [AddCommGroup W] [Module K W]
  [VertexSuperAlgebra K W] {g : SuperLie I K} {F : GhostFields g W} {M : MatterCurrents F} {X : Type*} [AddCommGroup X]
  [Module K X] (C : ComplexModule M X) (hF : F.Positive) {J : Set I} {n : ℤ}

include hF

/-- **The square of the BRST operator of the module is zero.** It is assumed that the energy of the ghosts is
diagonalizable on the vertex superalgebra of the complex with the eigenvalues `0, 1, 2, …`. -/
theorem Q_sq (x : X) : C.Q (C.Q x) = 0 := by
  have h : C.Q (C.Q x) = -C.Q (C.Q x) := (C.Q_act M.q_par 0 x).trans (by
    rw [M.Q_q hF, map_zero, LinearMap.zero_apply, zero_add, Parity.koszulSign_odd_odd, neg_smul, one_smul]; rfl)
  rw [eq_neg_iff_add_eq_zero, ← two_smul K] at h
  have : CharZero K := algebraRat.charZero K
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- **The coboundaries are cocycles**, under the same assumption. -/
theorem coboundaries_le_cocycles : C.coboundaries J n ≤ C.cocycles J n := by
  intro x hx
  obtain ⟨y, hy, hyn, rfl⟩ := C.mem_coboundaries.mp hx
  rw [mem_Rel] at hy
  refine C.mem_cocycles.mpr ⟨C.mem_Rel.mpr ⟨C.Q_mem hy.1, fun a ha => ⟨?_, ?_⟩⟩, ?_, C.Q_sq hF y⟩
  · -- the Cartan relation
    have h := M.b_q a 0
    rw [Nat.cast_zero, ite_eq_left rfl] at h
    rw [Q, C.mod.zero_act (F.b_par a) M.q_par, h, (hy.2 a ha).1, map_zero, smul_zero, add_zero, map_smul,
      LinearMap.smul_apply, (hy.2 a ha).2, smul_zero]
  · exact C.mod.zero_act_eq_zero (M.tot_par a) (by have h := M.tot_q hF a 0; rwa [Nat.cast_zero] at h) (hy.2 a ha).2 0
  · rw [C.num_Q, hyn, map_smul]
    push_cast
    module

end Field

/-! ### The action of the cohomology algebra -/

/-- The modes of the elements of the relative complex in `W` preserve the relative complex of the module. -/
private theorem act_mem_Rel {u : W} (hu : u ∈ (M.Rel J).carrier) {x : X} (hx : x ∈ C.Rel J) (m : ℤ) :
    C.mod.act m u x ∈ C.Rel J := by
  rw [mem_Rel] at hx ⊢
  exact ⟨C.act_mem m u x hx.1, fun a ha => ⟨
    C.mod.zero_act_eq_zero (F.b_par a) (M.mem_Rel.mp hu a ha).1 (hx.2 a ha).1 m,
    C.mod.zero_act_eq_zero (M.tot_par a) (M.mem_Rel.mp hu a ha).2 (hx.2 a ha).2 m⟩⟩

/-- The modes of the cocycles of the ghost number zero in `W` map cocycles to cocycles. -/
theorem act_mem_cocycles {u : W} (hu : u ∈ M.cocycles J 0) {x : X} (hx : x ∈ C.cocycles J n) (m : ℤ) :
    C.mod.act m u x ∈ C.cocycles J n := by
  obtain ⟨h1, h2, h3⟩ := M.mem_cocycles.mp hu
  obtain ⟨k1, k2, k3⟩ := C.mem_cocycles.mp hx
  refine C.mem_cocycles.mpr ⟨C.act_mem_Rel h1 k1 m, ?_, C.mod.zero_act_eq_zero M.q_par h3 k3 m⟩
  rw [C.num_act, h2, k2, Int.cast_zero, zero_smul, map_zero, LinearMap.zero_apply, zero_add, map_smul]

/-- The modes of the cocycles of the ghost number zero in `W` map coboundaries to coboundaries. -/
theorem act_mem_coboundaries {u : W} (hu : u ∈ M.cocycles J 0) {x : X} (hx : x ∈ C.coboundaries J n) (m : ℤ) :
    C.mod.act m u x ∈ C.coboundaries J n := by
  obtain ⟨y, hy, hyn, rfl⟩ := C.mem_coboundaries.mp hx
  -- `Q(u'₍ₘ₎y) = u₍ₘ₎Qy` for `u' = u₀ - u₁`
  have h : ∀ r, proj (𝕜 := 𝕜) r u ∈ M.cocycles J 0 := fun r => (M.cocycleSubalgebra J).proj_mem' r hu
  have hu' := M.mem_cocycles.mp (sub_mem (h Parity.even) (h Parity.odd))
  refine C.mem_coboundaries.mpr ⟨_, C.act_mem_Rel hu'.1 hy m, ?_, ?_⟩
  · rw [C.num_act, hu'.2.1, hyn, Int.cast_zero, zero_smul, map_zero, LinearMap.zero_apply, zero_add, map_smul]
  · have h1 : prod (𝕜 := 𝕜) 0 M.q (proj (𝕜 := 𝕜) Parity.even u - proj (𝕜 := 𝕜) Parity.odd u) = 0 := hu'.2.2
    rw [Q, C.mod.odd_zero_act M.q_par, h1, map_zero, LinearMap.zero_apply, zero_add]
    simp only [map_sub, proj_self, proj_ne Parity.even Parity.odd (by decide),
      proj_ne Parity.odd Parity.even (by decide), sub_zero, zero_sub, sub_neg_eq_add]
    rw [proj_add]

/-- The modes of the coboundaries of the ghost number zero in `W` map cocycles to coboundaries. -/
theorem coboundary_act_mem {u : W} (hu : u ∈ M.coboundaries J 0) {x : X} (hx : x ∈ C.cocycles J n) (m : ℤ) :
    C.mod.act m u x ∈ C.coboundaries J n := by
  obtain ⟨y, hy, hyn, rfl⟩ := M.mem_coboundaries.mp hu
  obtain ⟨k1, k2, k3⟩ := C.mem_cocycles.mp hx
  refine C.mem_coboundaries.mpr ⟨C.mod.act m y x, C.act_mem_Rel hy k1 m, ?_, ?_⟩
  · rw [C.num_act, hyn, k2, map_smul, LinearMap.smul_apply, map_smul, ← add_smul, ← Int.cast_add]
    congr 2
    omega
  · rw [Q, C.mod.odd_zero_act M.q_par, show C.mod.act 0 M.q x = 0 from k3, map_zero, add_zero]
    rfl

variable (J n)

/-- **The cohomology of a module over a BRST complex is a module over the cohomology algebra** `H J 0` of the complex,
in every ghost number `n`. The action is `[u]₍ₘ₎[x] = [u₍ₘ₎x]`. -/
def moduleH : VertexSuperModule 𝕜 (M.H J 0) (C.H J n) :=
  (((C.mod.comap (M.cocycleSubalgebra J).valHom).ofSubmodule (N := C.cocycles J n) fun m u _ hx =>
      C.act_mem_cocycles u.2 hx m).quotient (N := (C.coboundaries J n).comap (C.cocycles J n).subtype)
        fun m u _ hx => C.act_mem_coboundaries u.2 hx m).descend (M.coboundaryIdeal J) fun m u hu =>
          LinearMap.ext fun c => by
            obtain ⟨x, rfl⟩ := C.cls_surjective J n c
            exact C.cls_eq_zero.mpr (C.coboundary_act_mem hu x.2 m)

/-- **The formula** `[u]₍ₘ₎[x] = [u₍ₘ₎x]` for the action of the cohomology algebra. -/
theorem moduleH_act (m : ℤ) (u : (M.cocycleSubalgebra J).carrier) (x : C.cocycles J n) :
    (C.moduleH J n).act m (M.cohomologyClass J u) (C.cls J n x) =
      C.cls J n ⟨C.mod.act m u.1 x.1, C.act_mem_cocycles u.2 x.2 m⟩ := rfl

end ComplexModule

/-! ### The sign operator of the cohomology -/

namespace ComplexModule

variable {M : MatterCurrents F} {X : Type*} [AddCommGroup X] [Module 𝕜 X] (C : ComplexModule M X)
  (σ : ModuleSign C.mod) (h₁ : ∀ x ∈ C.carrier, σ.sign x ∈ C.carrier)
  (h₂ : ∀ x, C.num (σ.sign x) = σ.sign (C.num x)) (J : Set I) (n : ℤ)

/-- If a mode of a homogeneous element annihilates a vector `x`, then it annihilates `σ(x)`. -/
private theorem act_sign_eq_zero {p : Parity} {u : W} (hu : proj (𝕜 := 𝕜) p u = u) {m : ℤ} {x : X}
    (hx : C.mod.act m u x = 0) : C.mod.act m u (σ.sign x) = 0 := by
  have h := σ.sign_act m hu x
  rw [hx, map_zero] at h
  have h' := congrArg (Parity.koszulSign 𝕜 p Parity.odd • ·) h
  simpa only [smul_smul, Parity.koszulSign_mul_self, one_smul, smul_zero] using h'.symm

/-- The sign operator anticommutes with the BRST operator. -/
private theorem Q_sign (x : X) : C.Q (σ.sign x) = -σ.sign (C.Q x) := by
  have h := σ.sign_act 0 M.q_par x
  rw [Parity.koszulSign_odd_odd, neg_smul, one_smul] at h
  rw [Q, h, neg_neg]

variable {J n}

include h₁ in
/-- The sign operator preserves the complex relative to `J`. -/
private theorem sign_mem_Rel {x : X} (hx : x ∈ C.Rel J) : σ.sign x ∈ C.Rel J := by
  rw [mem_Rel] at hx ⊢
  exact ⟨h₁ x hx.1, fun a ha => ⟨C.act_sign_eq_zero σ (F.b_par a) (hx.2 a ha).1,
    C.act_sign_eq_zero σ (M.tot_par a) (hx.2 a ha).2⟩⟩

include h₁ h₂ in
/-- The sign operator maps cocycles to cocycles. -/
theorem sign_mem_cocycles {x : X} (hx : x ∈ C.cocycles J n) : σ.sign x ∈ C.cocycles J n := by
  obtain ⟨h3, h4, h5⟩ := C.mem_cocycles.mp hx
  exact C.mem_cocycles.mpr ⟨C.sign_mem_Rel σ h₁ h3, by rw [h₂, h4, map_smul],
    by rw [C.Q_sign, h5, map_zero, neg_zero]⟩

include h₁ h₂ in
/-- The sign operator maps coboundaries to coboundaries. -/
theorem sign_mem_coboundaries {x : X} (hx : x ∈ C.coboundaries J n) : σ.sign x ∈ C.coboundaries J n := by
  obtain ⟨y, h3, h4, rfl⟩ := C.mem_coboundaries.mp hx
  exact C.mem_coboundaries.mpr ⟨-σ.sign y, neg_mem (C.sign_mem_Rel σ h₁ h3),
    by rw [map_neg, h₂, h4, map_smul, smul_neg], by rw [map_neg, C.Q_sign, neg_neg]⟩

variable (J n)

/-- **The sign operator of the cohomology**: let `σ` be a sign operator of a module over a BRST complex that preserves
the complex and commutes with the operator of the ghost number. Then `[x] ↦ [σ(x)]` is a sign operator of the cohomology
as a module over the cohomology algebra. -/
def signH : ModuleSign (C.moduleH J n) where
  sign := Submodule.mapQ _ _ (σ.sign.restrict fun _ hx => C.sign_mem_cocycles σ h₁ h₂ hx)
    fun _ hx => C.sign_mem_coboundaries σ h₁ h₂ hx
  sign_sign c := by
    obtain ⟨x, rfl⟩ := C.cls_surjective J n c
    exact congrArg (C.cls J n) (Subtype.ext (σ.sign_sign x.1))
  sign_act {m p u} hu c := by
    obtain ⟨u, rfl⟩ := M.cohomologyClass_surjective J u
    obtain ⟨x, rfl⟩ := C.cls_surjective J n c
    -- replace the representative by its part of the parity `p`
    rw [← VertexAlgHom.map_proj] at hu
    rw [← hu]
    exact congrArg (C.cls J n) (Subtype.ext (σ.sign_act m (proj_self (𝕜 := 𝕜) p u.1) x.1))

/-- The sign operator maps the class of a cocycle `x` to the class of `σ(x)`. -/
theorem signH_cls (x : C.cocycles J n) : (C.signH σ h₁ h₂ J n).sign (C.cls J n x) =
    C.cls J n ⟨σ.sign x.1, C.sign_mem_cocycles σ h₁ h₂ x.2⟩ := rfl

end ComplexModule

end VertexAlgebraTools
