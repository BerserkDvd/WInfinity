module

public import VertexAlgebraTools.Basic.Homomorphisms

/-!
# The parity automorphism of a vertex superalgebra

Let `V` be a vertex superalgebra over a commutative `ℚ`-algebra. For a parity `q` the operator `signTwist q` is
`v ↦ (-1)^{q|v|} v` on the vectors `v` that are even or odd (`signTwist_of_homog`). This is the sign for a vector of the
parity `q` that is moved past `v`. For even `q` the operator is the identity, and `signTwist .odd` maps `v = v₀ + v₁`
with the even part `v₀` and the odd part `v₁` to `v₀ - v₁` (`signTwist_odd`).

* `signTwist_prod`: `signTwist q` commutes with the modes of a vector `u` that is even or odd, up to the sign
  `(-1)^{q|u|}`. The product of `signTwist q` and `signTwist q'` is `signTwist (q + q')` (`signTwist_signTwist`), so the
  square of `signTwist q` is the identity (`signTwist_self`).
* `signTwistHom`: `signTwist q` is an automorphism of the vertex superalgebra. For odd `q` it is called **the parity
  automorphism**.
* `map_signTwist`: homomorphisms of vertex superalgebras commute with these operators.
-/

@[expose] public section

noncomputable section

open VertexAlgebraTools.VertexSuperAlgebra

/-! ### The operators -/

namespace VertexAlgebraTools

section

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]

/-- **The operator `v ↦ (-1)^{q|v|} v`** for a parity `q`. -/
def signTwist (q : Parity) : Module.End 𝕜 V :=
  proj (𝕜 := 𝕜) Parity.even + Parity.koszulSign 𝕜 q Parity.odd • proj (𝕜 := 𝕜) Parity.odd

/-- The value of `signTwist q` on a homogeneous vector. -/
theorem signTwist_of_homog (q : Parity) {p : Parity} {v : V} (hv : proj (𝕜 := 𝕜) p v = v) :
    signTwist (𝕜 := 𝕜) q v = Parity.koszulSign 𝕜 q p • v := by
  rw [signTwist, LinearMap.add_apply, LinearMap.smul_apply]
  cases p with
  | even => rw [hv, proj_eq_zero_of_homog (by decide) hv, smul_zero, add_zero, Parity.koszulSign_even_right, one_smul]
  | odd => rw [hv, proj_eq_zero_of_homog (by decide) hv, zero_add]

/-- The operator `v ↦ (-1)^{q|v|} v` commutes with the modes of a homogeneous vector `u` up to the sign
`(-1)^{q|u|}`. -/
theorem signTwist_prod (q : Parity) {p : Parity} {u : V} (hu : proj (𝕜 := 𝕜) p u = u) (n : ℤ) (v : V) :
    signTwist (𝕜 := 𝕜) q (prod (𝕜 := 𝕜) n u v) =
      Parity.koszulSign 𝕜 q p • prod (𝕜 := 𝕜) n u (signTwist (𝕜 := 𝕜) q v) := by
  have h : ∀ r, signTwist (𝕜 := 𝕜) q (prod (𝕜 := 𝕜) n u (proj (𝕜 := 𝕜) r v)) =
      Parity.koszulSign 𝕜 q p • prod (𝕜 := 𝕜) n u (signTwist (𝕜 := 𝕜) q (proj (𝕜 := 𝕜) r v)) := fun r => by
    rw [signTwist_of_homog q (isHomog_prod n hu (proj_self r v)), signTwist_of_homog q (proj_self r v),
      Parity.koszulSign_add_right, map_smul, smul_smul]
  rw [← proj_add (𝕜 := 𝕜) v]
  simp only [map_add, h, smul_add]

end

section

variable {K A : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]

/-- The product of the operators `v ↦ (-1)^{q|v|} v` for two parities. -/
theorem signTwist_signTwist (q q' : Parity) (v : A) :
    signTwist (𝕜 := K) q (signTwist (𝕜 := K) q' v) = signTwist (𝕜 := K) (q + q') v := by
  have h : ∀ r, signTwist (𝕜 := K) q (signTwist (𝕜 := K) q' (proj (𝕜 := K) r v)) =
      signTwist (𝕜 := K) (q + q') (proj (𝕜 := K) r v) := fun r => by
    rw [signTwist_of_homog q' (proj_self r v), map_smul, signTwist_of_homog q (proj_self r v),
      signTwist_of_homog _ (proj_self r v), smul_smul, Parity.koszulSign_add_left, mul_comm]
  rw [← proj_add (𝕜 := K) v]
  simp only [map_add, h]

/-- The operator `v ↦ (-1)^{q|v|} v` for the even parity `q` is the identity. -/
theorem signTwist_even (v : A) : signTwist (𝕜 := K) Parity.even v = v := by
  rw [signTwist, LinearMap.add_apply, LinearMap.smul_apply, Parity.koszulSign_even_left, one_smul, proj_add]

/-- The square of the operator `v ↦ (-1)^{q|v|} v` is the identity. -/
theorem signTwist_self (q : Parity) (v : A) : signTwist (𝕜 := K) q (signTwist (𝕜 := K) q v) = v := by
  rw [signTwist_signTwist, Parity.add_self, signTwist_even]

end

/-! ### The automorphism, and maps that preserve the parity -/

section

variable {K V W : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
  [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]

/-- Homomorphisms of vertex superalgebras commute with the operators `v ↦ (-1)^{q|v|} v`. -/
theorem map_signTwist (f : VertexAlgHom K V W) (q : Parity) (v : V) :
    f (signTwist (𝕜 := K) q v) = signTwist (𝕜 := K) q (f v) := by
  simp only [signTwist, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, f.map_proj]

variable (K V) in
/-- **The parity automorphism**: the operator `v ↦ (-1)^{q|v|} v` for a parity `q` is a homomorphism of vertex
superalgebras. -/
def signTwistHom (q : Parity) : VertexAlgHom K V V where
  toLinearMap := signTwist q
  map_proj' r v := by
    rw [signTwist_of_homog q (proj_self r v)]
    simp only [signTwist, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, proj_comp]
    cases r <;> simp
  map_vac' := by rw [signTwist_of_homog q proj_vac, Parity.koszulSign_even_right, one_smul]
  map_T' v := by simp only [signTwist, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, proj_T]
  map_prod' n u v := by
    have h : ∀ r, signTwist (𝕜 := K) q (prod (𝕜 := K) n (proj (𝕜 := K) r u) v) =
        prod (𝕜 := K) n (signTwist (𝕜 := K) q (proj (𝕜 := K) r u)) (signTwist (𝕜 := K) q v) := fun r => by
      rw [signTwist_prod q (proj_self r u), signTwist_of_homog q (proj_self r u), map_smul, LinearMap.smul_apply]
    rw [← proj_add (𝕜 := K) u]
    simp only [map_add, LinearMap.add_apply, h]

/-- The value of the parity automorphism. -/
theorem signTwistHom_apply (q : Parity) (v : V) : signTwistHom K V q v = signTwist (𝕜 := K) q v := rfl

end

section

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-- The parity automorphism maps a vector to its even part minus its odd part. -/
theorem signTwist_odd (v : V) :
    signTwist (𝕜 := R) .odd v = proj (𝕜 := R) .even v - proj (𝕜 := R) .odd v := by
  rw [signTwist, LinearMap.add_apply, LinearMap.smul_apply, Parity.koszulSign_odd_odd, neg_one_smul, sub_eq_add_neg]

end

end VertexAlgebraTools
