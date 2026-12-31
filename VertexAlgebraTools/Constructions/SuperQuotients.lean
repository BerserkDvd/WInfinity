module

public import VertexAlgebraTools.Basic.SuperLowPoles
public import VertexAlgebraTools.Constructions.Transfer

/-!
# Subalgebras, homomorphisms and quotients of vertex superalgebras

This file contains constructions for vertex superalgebras over a commutative `ℚ`-algebra. The universal property of a
quotient and the quotient by the null vectors are in `VertexAlgebraTools.SimpleQuotients.Quotients`, where an ideal is a
`VertexIdeal`. This structure has the same content as `SuperIdeal`.

* `zeroKer S`: the vectors that are annihilated by the zero modes `u₍₀₎` of all elements `u` of a set `S` of homogeneous
  vectors form a vertex subalgebra, because these zero modes are derivations of all products up to signs.
* `comapSubalgebra`, `subalgebraHom`: the preimage of a vertex subalgebra under a homomorphism, and the restriction of
  a homomorphism to vertex subalgebras. `inverseHom`: the inverse of a bijective homomorphism is a homomorphism.
  `equivOfBijective`: a bijective homomorphism is an isomorphism.
* `SuperIdeal`, `SuperIdeal.quotient`: the quotient of a vertex superalgebra by a two-sided ideal is a vertex
  superalgebra.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]

/-! ### Kernels of zero modes -/

/-- The zero mode of a homogeneous vector of the parity `p` changes the parity by `p`. -/
theorem zeroMode_proj {p : Parity} {u : V} (hu : proj (𝕜 := 𝕜) p u = u) (q : Parity) (x : V) :
    prod (𝕜 := 𝕜) 0 u (proj (𝕜 := 𝕜) q x) = proj (𝕜 := 𝕜) (p + q) (prod (𝕜 := 𝕜) 0 u x) := by
  have h0 := proj_prod (𝕜 := 𝕜) 0 p Parity.even u x
  have h1 := proj_prod (𝕜 := 𝕜) 0 p Parity.odd u x
  rw [hu] at h0 h1
  conv_rhs => rw [← proj_add (𝕜 := 𝕜) x, map_add, map_add]
  cases q with
  | even => rw [h0, proj_eq_zero_of_homog (by cases p <;> decide) h1, add_zero]
  | odd => rw [h1, proj_eq_zero_of_homog (by cases p <;> decide) h0, zero_add]

/-- The vectors that are annihilated by the zero modes of the elements of a set `S` of homogeneous vectors form a vertex
subalgebra. -/
def zeroKer (S : Set V) (hS : ∀ u ∈ S, ∃ p, proj (𝕜 := 𝕜) p u = u) : VertexSubalgebra 𝕜 V where
  carrier := ⨅ u ∈ S, LinearMap.ker (prod (𝕜 := 𝕜) 0 u)
  proj_mem' q x hx := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
    intro u hu
    obtain ⟨p, hp⟩ := hS u hu
    rw [zeroMode_proj hp, hx u hu, map_zero]
  vac_mem' := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    exact fun u _ => prod_vac_nonneg 0 _ le_rfl
  T_mem' {x} hx := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
    intro u hu
    rw [prod_T_right, hx u hu, map_zero, Int.cast_zero, zero_smul, add_zero]
  prod_mem' n x y hx hy := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx hy ⊢
    intro u hu
    obtain ⟨p, hp⟩ := hS u hu
    have hq : ∀ q, prod (𝕜 := 𝕜) 0 u (prod (𝕜 := 𝕜) n (proj (𝕜 := 𝕜) q x) y) = 0 := fun q => by
      rw [prod_zero_deriv (𝕜 := 𝕜) y n hp (proj_self (𝕜 := 𝕜) q x), zeroMode_proj hp, hx u hu, hy u hu, map_zero,
        map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
    rw [← proj_add (𝕜 := 𝕜) x, map_add, LinearMap.add_apply, map_add, hq, hq, add_zero]

/-- The elements of `zeroKer S`. -/
theorem mem_zeroKer {S : Set V} {hS : ∀ u ∈ S, ∃ p, proj (𝕜 := 𝕜) p u = u} {x : V} :
    x ∈ (zeroKer S hS).carrier ↔ ∀ u ∈ S, prod (𝕜 := 𝕜) 0 u x = 0 := by
  simp only [zeroKer, Submodule.mem_iInf, LinearMap.mem_ker]

/-! ### Homomorphisms -/

section Hom

variable {W : Type*} [AddCommGroup W] [Module 𝕜 W]

/-- The preimage of a vertex subalgebra under a homomorphism. -/
def comapSubalgebra [VertexSuperAlgebra 𝕜 W] (f : VertexAlgHom 𝕜 V W) (S : VertexSubalgebra 𝕜 W) :
    VertexSubalgebra 𝕜 V where
  carrier := S.carrier.comap f.toLinearMap
  proj_mem' p x hx := Submodule.mem_comap.mpr ((f.map_proj p x) ▸ S.proj_mem' p hx)
  vac_mem' := Submodule.mem_comap.mpr (f.map_vac ▸ S.vac_mem')
  T_mem' {x} hx := Submodule.mem_comap.mpr ((f.map_T x) ▸ S.T_mem' hx)
  prod_mem' n x y hx hy := Submodule.mem_comap.mpr ((f.map_prod n x y) ▸ S.prod_mem' n hx hy)

/-- The restriction of a homomorphism to vertex subalgebras. -/
def subalgebraHom [VertexSuperAlgebra 𝕜 W] (f : VertexAlgHom 𝕜 V W) {S : VertexSubalgebra 𝕜 V}
    {S' : VertexSubalgebra 𝕜 W} (h : ∀ v ∈ S.carrier, f v ∈ S'.carrier) : VertexAlgHom 𝕜 S.carrier S'.carrier where
  toLinearMap := f.toLinearMap.restrict h
  map_proj' q v := Subtype.ext (f.map_proj q v.1)
  map_vac' := Subtype.ext f.map_vac
  map_T' v := Subtype.ext (f.map_T v.1)
  map_prod' n v w := Subtype.ext (f.map_prod n v.1 w.1)

/-- **The inverse of a bijective homomorphism** of vertex superalgebras. -/
def inverseHom [VertexSuperAlgebra 𝕜 W] (f : VertexAlgHom 𝕜 V W) (hf : Function.Bijective f) : VertexAlgHom 𝕜 W V :=
  let e := LinearEquiv.ofBijective f.toLinearMap hf
  have h : ∀ x, f (e.symm x) = x := e.apply_symm_apply
  { toLinearMap := e.symm.toLinearMap
    map_proj' := fun p x => hf.1 ((h _).trans (by rw [f.map_proj]; exact congrArg _ (h x).symm))
    map_vac' := hf.1 ((h _).trans f.map_vac.symm)
    map_T' := fun x => hf.1 ((h _).trans (by rw [f.map_T]; exact congrArg _ (h x).symm))
    map_prod' := fun n x y => hf.1 ((h _).trans (by
      rw [f.map_prod]; exact congrArg₂ (fun u v => prod (𝕜 := 𝕜) n u v) (h x).symm (h y).symm)) }

/-- A bijective homomorphism maps the value of its inverse to the argument. -/
theorem apply_inverseHom [VertexSuperAlgebra 𝕜 W] (f : VertexAlgHom 𝕜 V W) (hf : Function.Bijective f) (x : W) :
    f (inverseHom f hf x) = x := (LinearEquiv.ofBijective f.toLinearMap hf).apply_symm_apply x

/-- The inverse of a bijective homomorphism maps the image of a vector to this vector. -/
theorem inverseHom_apply [VertexSuperAlgebra 𝕜 W] (f : VertexAlgHom 𝕜 V W) (hf : Function.Bijective f) (x : V) :
    inverseHom f hf (f x) = x := (LinearEquiv.ofBijective f.toLinearMap hf).symm_apply_apply x

/-- **A bijective homomorphism of vertex superalgebras is an isomorphism.** -/
def equivOfBijective [VertexSuperAlgebra 𝕜 W] (f : VertexAlgHom 𝕜 V W) (hf : Function.Bijective f) :
    VertexAlgEquiv 𝕜 V W where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_vac' := f.map_vac
  map_prod' := f.map_prod

end Hom

/-! ### Quotients by ideals -/

variable (𝕜 V) in
/-- A two-sided ideal of a vertex superalgebra that contains the even and the odd parts of its elements. -/
structure SuperIdeal where
  /-- The vectors of the ideal. -/
  carrier : Submodule 𝕜 V
  /-- It contains the even and the odd parts of its elements. -/
  proj_mem : ∀ (p : Parity), ∀ x ∈ carrier, proj (𝕜 := 𝕜) p x ∈ carrier
  /-- It is a left ideal for all products. -/
  left : ∀ (n : ℤ) (a : V), ∀ x ∈ carrier, prod (𝕜 := 𝕜) n a x ∈ carrier
  /-- It is a right ideal for all products. -/
  right : ∀ (n : ℤ) (a : V), ∀ x ∈ carrier, prod (𝕜 := 𝕜) n x a ∈ carrier

namespace SuperIdeal

variable (I : SuperIdeal 𝕜 V)

/-- The products on the quotient by an ideal. -/
def quotProd (n : ℤ) : (V ⧸ I.carrier) →ₗ[𝕜] (V ⧸ I.carrier) →ₗ[𝕜] (V ⧸ I.carrier) :=
  I.carrier.liftQ
    { toFun := fun x => I.carrier.mapQ I.carrier (prod (𝕜 := 𝕜) n x) (I.left n x)
      map_add' := fun x₁ x₂ => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
        congrArg I.carrier.mkQ (LinearMap.congr_fun (map_add (prod (𝕜 := 𝕜) n) x₁ x₂) y))
      map_smul' := fun r x => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
        congrArg I.carrier.mkQ (LinearMap.congr_fun (map_smul (prod (𝕜 := 𝕜) n) r x) y)) }
    fun x hx => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
      (Submodule.Quotient.mk_eq_zero _).mpr (I.right n y x hx))

/-- **The quotient of a vertex superalgebra by an ideal** is a vertex superalgebra. -/
@[reducible] def quotient : VertexSuperAlgebra 𝕜 (V ⧸ I.carrier) where
  proj p := I.carrier.mapQ I.carrier (proj (𝕜 := 𝕜) p) (I.proj_mem p)
  proj_add := by rintro ⟨x⟩; exact congrArg I.carrier.mkQ (proj_add x)
  proj_comp p q := by
    rintro ⟨x⟩
    refine (congrArg I.carrier.mkQ (proj_comp p q x)).trans ?_
    split <;> rfl
  vac := I.carrier.mkQ (vac (𝕜 := 𝕜))
  proj_vac := congrArg I.carrier.mkQ proj_vac
  T := I.carrier.mapQ I.carrier (T (𝕜 := 𝕜)) fun x hx => by
    rw [Submodule.mem_comap, ← prod_neg_two_vac]; exact I.right _ _ _ hx
  proj_T p := by rintro ⟨x⟩; exact congrArg I.carrier.mkQ (proj_T p x)
  T_vac := congrArg I.carrier.mkQ T_vac
  prod := I.quotProd
  proj_prod n p q := by rintro ⟨x⟩ ⟨y⟩; exact congrArg I.carrier.mkQ (proj_prod n p q x y)
  truncation := by
    rintro ⟨x⟩ ⟨y⟩
    obtain ⟨N, hN⟩ := truncation (𝕜 := 𝕜) x y
    exact ⟨N, fun n hn => congrArg I.carrier.mkQ (hN n hn)⟩
  vac_neg_one := by rintro ⟨x⟩; exact congrArg I.carrier.mkQ (vac_neg_one x)
  vac_prod_ne n := by rintro ⟨x⟩ hn; exact congrArg I.carrier.mkQ (vac_prod_ne n x hn)
  prod_vac_neg_one := by rintro ⟨x⟩; exact congrArg I.carrier.mkQ (prod_vac_neg_one x)
  prod_vac_nonneg n := by rintro ⟨x⟩ hn; exact congrArg I.carrier.mkQ (prod_vac_nonneg n x hn)
  prod_T_left n := by rintro ⟨x⟩ ⟨y⟩; exact congrArg I.carrier.mkQ (prod_T_left n x y)
  T_prod n := by rintro ⟨x⟩ ⟨y⟩; exact congrArg I.carrier.mkQ (T_prod n x y)
  borcherds := by
    rintro p q ⟨x⟩ ⟨y⟩ ⟨z⟩ m n k hx hy
    -- replace `x` and `y` by homogeneous vectors, and use that both sums are finite
    change I.carrier.mkQ (proj (𝕜 := 𝕜) p x) = I.carrier.mkQ x at hx
    change I.carrier.mkQ (proj (𝕜 := 𝕜) q y) = I.carrier.mkQ y at hy
    change finiteSum (fun j => genChoose (m : 𝕜) j •
        I.quotProd (m + n - j) (I.quotProd (k + j) (I.carrier.mkQ x) (I.carrier.mkQ y)) (I.carrier.mkQ z)) =
      finiteSum fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
        (I.quotProd (m + k - j) (I.carrier.mkQ x) (I.quotProd (n + j) (I.carrier.mkQ y) (I.carrier.mkQ z)) -
          (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) •
            I.quotProd (n + k - j) (I.carrier.mkQ y) (I.quotProd (m + j) (I.carrier.mkQ x) (I.carrier.mkQ z)))
    rw [← hx, ← hy]
    have h := congrArg I.carrier.mkQ
      (borcherds (𝕜 := 𝕜) z m n k (proj_self (𝕜 := 𝕜) p x) (proj_self (𝕜 := 𝕜) q y))
    rw [map_finiteSum, map_finiteSum] at h
    · exact h
    · obtain ⟨N₁, h₁⟩ := truncation_nat (𝕜 := 𝕜) (proj (𝕜 := 𝕜) q y) z n
      obtain ⟨N₂, h₂⟩ := truncation_nat (𝕜 := 𝕜) (proj (𝕜 := 𝕜) p x) z m
      exact ⟨max N₁ N₂, fun j hj => by
        rw [h₁ j (le_of_max_le_left hj), h₂ j (le_of_max_le_right hj), map_zero, map_zero, smul_zero, sub_self,
          smul_zero]⟩
    · obtain ⟨N, hN⟩ := truncation_nat (𝕜 := 𝕜) (proj (𝕜 := 𝕜) p x) (proj (𝕜 := 𝕜) q y) k
      exact ⟨N, fun j hj => by rw [hN j hj, map_zero, LinearMap.zero_apply, smul_zero]⟩

end SuperIdeal

end VertexAlgebraTools
