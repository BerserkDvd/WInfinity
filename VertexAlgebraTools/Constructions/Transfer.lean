module

public import VertexAlgebraTools.Basic.ParityOperators
public import VertexAlgebraTools.Basic.EvenAlgebras

/-!
# Transfer of vertex algebra structures

The first three constructions make a module into a vertex superalgebra. They are definitions and not instances. Each of
them has a version for algebras without odd vectors, whose result is a `VertexAlgebra`.

* `VertexAlgebraTools.VertexSuperAlgebra.ofInjective`, `VertexAlgebraTools.VertexAlgebra.ofInjective`: let bilinear
  products and parity projections on `U` become those of a vertex superalgebra `V` under an injective semilinear map
  `U → V` whose range contains the vacuum. Then `U` is a vertex superalgebra. Examples are subalgebras and forms over a
  smaller ring of parameters, for example over `ℚ[t]` in an algebra over `ℚ(t)`. (Forms over `ℤ` are not included,
  because all base rings contain `ℚ`.)
* `VertexAlgebraTools.VertexSuperAlgebra.restrictScalars`, `VertexAlgebraTools.VertexAlgebra.restrictScalars`: a vertex
  superalgebra over `S` is a vertex superalgebra over `R`, if `S` is an `R`-algebra.
* `VertexAlgebraTools.VertexSuperAlgebra.ofSpanning`, `VertexAlgebraTools.VertexAlgebra.ofSpanning`: let bilinear
  products and parity projections on `V` extend those of a vertex superalgebra `U` along a semilinear map `U → V` whose
  range spans `V`. Then `V` is a vertex superalgebra. Examples are the base change and quotients. A linear map from `V`
  to a vertex superalgebra is a homomorphism if its composition with `U → V` is one (`isVertexHom_of_spanning`).
* `VertexAlgEquiv R V W`: the isomorphisms of vertex superalgebras, with the inverse (`symm`) and the composition
  (`trans`). A homomorphism `f : V → V` is an isomorphism, if `f ∘ f` is the parity automorphism, that is
  `f(f(v)) = v₀ - v₁` for `v = v₀ + v₁` with the even part `v₀` and the odd part `v₁`
  (`VertexAlgEquiv.ofSquareEqParity`).

In the first three constructions the map between the two spaces is a homomorphism (`ofInjective_isVertexHom`,
`restrictScalars_isVertexHom`, `ofSpanning_isVertexHom`) and preserves the parity
(`ofInjective_map_proj`, `restrictScalars_map_proj`, `ofSpanning_map_proj`).

*Proof.* If the map is injective, the axioms hold because they hold for the images. If its range spans `V`, it is enough
to check the axioms on the range, because both sides of an axiom are linear in each vector. In the Borcherds identity
both sides are sums with finitely many terms that are not zero, but the number of these terms depends on the vectors. So
one needs that two linear maps given by such sums are equal if they agree on the range (`finiteSum_eq_of_spanning`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Spaces without odd vectors -/

/-- The parity projections of a purely even space. -/
def evenProj (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] : Parity → V →ₗ[R] V
  | Parity.even => LinearMap.id
  | Parity.odd => 0

@[simp] theorem evenProj_even {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (a : V) :
    evenProj R V Parity.even a = a := rfl

@[simp] theorem evenProj_odd {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (a : V) :
    evenProj R V Parity.odd a = 0 := rfl

/-- Every semilinear map between purely even spaces preserves the parity. -/
theorem map_evenProj {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S} {U V : Type*} [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module S V] (φ : U →ₛₗ[σ] V) (q : Parity) (a : U) :
    φ (evenProj R U q a) = evenProj S V q (φ a) := by
  cases q
  · rfl
  · exact map_zero φ

/-- The parity projections of a vertex algebra without odd vectors. -/
theorem proj_eq_evenProj {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    (q : Parity) (a : V) : proj (𝕜 := R) q a = evenProj R V q a := by
  cases q
  · exact VertexAlgebra.proj_even_eq a
  · exact VertexAlgebra.odd_eq_zero a

/-! ### The two sides of the Borcherds identity -/

section Borcherds

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  {U V : Type*} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module S V]

/-- The two sides of the Borcherds identity for bilinear products `P`. -/
def borcherdsL (P : ℤ → V →ₗ[S] V →ₗ[S] V) (a b c : V) (m n k : ℤ) (j : ℕ) : V :=
  genChoose (m : S) j • P (m + n - j) (P (k + j) a b) c

@[inherit_doc borcherdsL]
def borcherdsR (P : ℤ → V →ₗ[S] V →ₗ[S] V) (a b c : V) (m n k : ℤ) (j : ℕ) : V :=
  ((-1 : S) ^ j * genChoose (k : S) j) •
    (P (m + k - j) a (P (n + j) b c) - intSign S k • P (n + k - j) b (P (m + j) a c))

/-- The right side of the Borcherds identity for bilinear products `P`, with a sign `κ` in front of the products in
which `b` stands before `a`. For vectors `a` and `b` of the parities `p` and `q` the sign is `κ = (-1)^{pq}`. -/
def superBorcherdsR (P : ℤ → V →ₗ[S] V →ₗ[S] V) (κ : S) (a b c : V) (m n k : ℤ) (j : ℕ) : V :=
  ((-1 : S) ^ j * genChoose (k : S) j) •
    (P (m + k - j) a (P (n + j) b c) - (intSign S k * κ) • P (n + k - j) b (P (m + j) a c))

/-- Without a sign `superBorcherdsR` is `borcherdsR`. -/
theorem superBorcherdsR_one (P : ℤ → V →ₗ[S] V →ₗ[S] V) (a b c : V) (m n k : ℤ) :
    superBorcherdsR P 1 a b c m n k = borcherdsR P a b c m n k := by
  funext j
  rw [superBorcherdsR, borcherdsR, mul_one]

theorem borcherdsL_eventually (P : ℤ → V →ₗ[S] V →ₗ[S] V)
    (hT : ∀ a b, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → P n a b = 0) (a b c : V) (m n k : ℤ) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → borcherdsL P a b c m n k j = 0 := by
  obtain ⟨N, hN⟩ := hT a b
  exact ⟨((N : ℤ) - k).toNat, fun j hj => by
    rw [borcherdsL, hN _ (by omega), map_zero, LinearMap.zero_apply, smul_zero]⟩

/-- The terms of the right side of the Borcherds identity vanish for large `j`. -/
theorem superBorcherdsR_eventually (P : ℤ → V →ₗ[S] V →ₗ[S] V)
    (hT : ∀ a b, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → P n a b = 0) (κ : S) (a b c : V) (m n k : ℤ) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → superBorcherdsR P κ a b c m n k j = 0 := by
  obtain ⟨N, hN⟩ := hT b c
  obtain ⟨M, hM⟩ := hT a c
  exact ⟨max ((N : ℤ) - n).toNat ((M : ℤ) - m).toNat, fun j hj => by
    rw [superBorcherdsR, hN _ (by omega), hM _ (by omega), map_zero, map_zero, smul_zero, sub_zero,
      smul_zero]⟩

theorem borcherdsR_eventually (P : ℤ → V →ₗ[S] V →ₗ[S] V)
    (hT : ∀ a b, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → P n a b = 0) (a b c : V) (m n k : ℤ) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → borcherdsR P a b c m n k j = 0 :=
  superBorcherdsR_one P a b c m n k ▸ superBorcherdsR_eventually P hT 1 a b c m n k

variable {φ : U →ₛₗ[σ] V} {P : ℤ → U →ₗ[R] U →ₗ[R] U} {Q : ℤ → V →ₗ[S] V →ₗ[S] V}

/-- If the semilinear map `φ` carries the products `P` to the products `Q`, then it carries the left side of the
Borcherds identity for `P` to the left side for `Q`. -/
theorem map_borcherdsL (h : ∀ (n : ℤ) (a b : U), φ (P n a b) = Q n (φ a) (φ b)) (a b c : U) (m n k : ℤ) (j : ℕ) :
    φ (borcherdsL P a b c m n k j) = borcherdsL Q (φ a) (φ b) (φ c) m n k j := by
  simp only [borcherdsL, map_smulₛₗ, map_genChoose, map_intCast, h]

/-- If the semilinear map `φ` carries the products `P` to the products `Q`, then it carries the right side of the
Borcherds identity for `P` to the right side for `Q`. -/
theorem map_superBorcherdsR (h : ∀ (n : ℤ) (a b : U), φ (P n a b) = Q n (φ a) (φ b)) (p q : Parity) (a b c : U)
    (m n k : ℤ) (j : ℕ) : φ (superBorcherdsR P (Parity.koszulSign R p q) a b c m n k j) =
      superBorcherdsR Q (Parity.koszulSign S p q) (φ a) (φ b) (φ c) m n k j := by
  simp only [superBorcherdsR, map_smulₛₗ, map_sub, map_mul, map_pow, map_neg, map_one, map_genChoose, map_intCast,
    map_intSign, LinearOPE.map_koszulSign, h]

end Borcherds

/-! ### Injective maps -/

section Injective

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  {U V : Type*} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module S V]

/-- A vertex superalgebra structure on `U`, pulled back along the injective semilinear map `φ`. The vacuum is `Ω`, the
products are `P n`, and the parity projections are `π q`. -/
@[instance_reducible]
def VertexSuperAlgebra.ofInjective [VertexSuperAlgebra S V] (φ : U →ₛₗ[σ] V) (hφ : Function.Injective φ) (Ω : U)
    (P : ℤ → U →ₗ[R] U →ₗ[R] U) (π : Parity → U →ₗ[R] U) (hΩ : φ Ω = vac (𝕜 := S))
    (hP : ∀ (n : ℤ) (a b : U), φ (P n a b) = prod (𝕜 := S) n (φ a) (φ b))
    (hπ : ∀ (q : Parity) (a : U), φ (π q a) = proj (𝕜 := S) q (φ a)) : VertexSuperAlgebra R U where
  proj := π
  proj_add a := hφ (by rw [map_add, hπ, hπ, proj_add])
  proj_comp p q a := hφ (by rw [hπ, hπ, proj_comp, apply_ite φ, hπ, map_zero])
  vac := Ω
  proj_vac := hφ (by rw [hπ, hΩ, proj_vac])
  T := (P (-2)).flip Ω
  proj_T p a := hφ (by
    rw [hπ, LinearMap.flip_apply, LinearMap.flip_apply, hP, hP, hΩ, hπ, prod_neg_two_vac, prod_neg_two_vac,
      proj_T])
  T_vac := hφ (by rw [LinearMap.flip_apply, hP, hΩ, prod_neg_two_vac, T_vac, map_zero])
  prod := P
  proj_prod n p q a b := hφ (by rw [hπ, hP, hπ, hπ, proj_prod])
  truncation a b := by
    obtain ⟨N, hN⟩ := truncation (𝕜 := S) (φ a) (φ b)
    exact ⟨N, fun n hn => hφ (by rw [hP, hN n hn, map_zero])⟩
  vac_neg_one b := hφ (by rw [hP, hΩ, vac_neg_one])
  vac_prod_ne n b hn := hφ (by rw [hP, hΩ, vac_prod_ne n _ hn, map_zero])
  prod_vac_neg_one a := hφ (by rw [hP, hΩ, prod_vac_neg_one])
  prod_vac_nonneg n a hn := hφ (by rw [hP, hΩ, prod_vac_nonneg n _ hn, map_zero])
  prod_T_left n a b := hφ (by
    rw [LinearMap.flip_apply, hP, hP, hΩ, prod_neg_two_vac, prod_T_left, map_smulₛₗ, hP, map_neg,
      map_intCast])
  T_prod n a b := hφ (by
    rw [LinearMap.flip_apply, hP, hP, hΩ, prod_neg_two_vac, T_prod, map_add, hP, hP,
      LinearMap.flip_apply, LinearMap.flip_apply, hP, hP, hΩ, prod_neg_two_vac, prod_neg_two_vac])
  borcherds {p q a b} c m n k ha hb := hφ (by
    change φ (finiteSum (borcherdsL P a b c m n k)) =
      φ (finiteSum (superBorcherdsR P (Parity.koszulSign R p q) a b c m n k))
    rw [map_finiteSum_of_injective φ hφ, map_finiteSum_of_injective φ hφ]
    simp only [map_borcherdsL hP, map_superBorcherdsR hP]
    exact borcherds (φ c) m n k (by rw [← hπ, ha]) (by rw [← hπ, hb]))

/-- The map along which the structure is pulled back is a homomorphism. -/
theorem VertexSuperAlgebra.ofInjective_isVertexHom [VertexSuperAlgebra S V] (φ : U →ₛₗ[σ] V) (hφ : Function.Injective φ)
    (Ω : U)
    (P : ℤ → U →ₗ[R] U →ₗ[R] U) (π : Parity → U →ₗ[R] U) (hΩ : φ Ω = vac (𝕜 := S))
    (hP : ∀ (n : ℤ) (a b : U), φ (P n a b) = prod (𝕜 := S) n (φ a) (φ b))
    (hπ : ∀ (q : Parity) (a : U), φ (π q a) = proj (𝕜 := S) q (φ a)) :
    letI := ofInjective φ hφ Ω P π hΩ hP hπ
    IsVertexHom φ :=
  letI := ofInjective φ hφ Ω P π hΩ hP hπ
  ⟨hΩ, hP⟩

/-- The map along which the structure is pulled back preserves the parity. -/
theorem VertexSuperAlgebra.ofInjective_map_proj [VertexSuperAlgebra S V] (φ : U →ₛₗ[σ] V) (hφ : Function.Injective φ)
    (Ω : U)
    (P : ℤ → U →ₗ[R] U →ₗ[R] U) (π : Parity → U →ₗ[R] U) (hΩ : φ Ω = vac (𝕜 := S))
    (hP : ∀ (n : ℤ) (a b : U), φ (P n a b) = prod (𝕜 := S) n (φ a) (φ b))
    (hπ : ∀ (q : Parity) (a : U), φ (π q a) = proj (𝕜 := S) q (φ a)) :
    letI := ofInjective φ hφ Ω P π hΩ hP hπ
    ∀ (q : Parity) (a : U), φ (proj (𝕜 := R) q a) = proj (𝕜 := S) q (φ a) := hπ

/-- A vertex algebra structure on `U`, pulled back along an injective semilinear map. -/
@[instance_reducible]
def VertexAlgebra.ofInjective [VertexAlgebra S V] (φ : U →ₛₗ[σ] V) (hφ : Function.Injective φ) (Ω : U)
    (P : ℤ → U →ₗ[R] U →ₗ[R] U) (hΩ : φ Ω = vac (𝕜 := S))
    (hP : ∀ (n : ℤ) (a b : U), φ (P n a b) = prod (𝕜 := S) n (φ a) (φ b)) : VertexAlgebra R U where
  toVertexSuperAlgebra := VertexSuperAlgebra.ofInjective φ hφ Ω P (evenProj R U) hΩ hP fun q a => by
    rw [map_evenProj, proj_eq_evenProj]
  odd_eq_zero _ := rfl

/-- The map along which the structure is pulled back is a homomorphism. -/
theorem VertexAlgebra.ofInjective_isVertexHom [VertexAlgebra S V] (φ : U →ₛₗ[σ] V) (hφ : Function.Injective φ) (Ω : U)
    (P : ℤ → U →ₗ[R] U →ₗ[R] U) (hΩ : φ Ω = vac (𝕜 := S))
    (hP : ∀ (n : ℤ) (a b : U), φ (P n a b) = prod (𝕜 := S) n (φ a) (φ b)) :
    letI := ofInjective φ hφ Ω P hΩ hP
    IsVertexHom φ :=
  letI := ofInjective φ hφ Ω P hΩ hP
  ⟨hΩ, hP⟩

end Injective

/-! ### Restriction of scalars -/

section Restrict

variable (R S V : Type*) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] [Algebra R S]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]

/-- The identity of `V`, semilinear over `algebraMap R S`. -/
def scalarMap : V →ₛₗ[algebraMap R S] V where
  toFun := id
  map_add' _ _ := rfl
  map_smul' c v := (algebraMap_smul S c v).symm

omit [Algebra ℚ R] [Algebra ℚ S] in
@[simp] theorem scalarMap_apply (v : V) : scalarMap R S V v = v := rfl

/-- Restriction of scalars: a vertex superalgebra over `S` is one over `R`. -/
@[instance_reducible]
def VertexSuperAlgebra.restrictScalars [VertexSuperAlgebra S V] : VertexSuperAlgebra R V :=
  ofInjective (scalarMap R S V) (fun _ _ h => h) (vac (𝕜 := S))
    (fun n => LinearMap.mk₂ R (fun a b => prod (𝕜 := S) n a b)
      (fun a b c => by rw [map_add, LinearMap.add_apply])
      (fun c a b => by
        rw [← algebraMap_smul S c a, map_smul, LinearMap.smul_apply, algebraMap_smul])
      (fun a b c => by rw [map_add])
      (fun c a b => by rw [← algebraMap_smul S c b, map_smul, algebraMap_smul]))
    (fun q => (proj (𝕜 := S) q).restrictScalars R) rfl (fun _ _ _ => rfl) (fun _ _ => rfl)

/-- The identity of `V` is a homomorphism from the algebra over `R` to the algebra over `S`. -/
theorem VertexSuperAlgebra.restrictScalars_isVertexHom [VertexSuperAlgebra S V] :
    letI := restrictScalars R S V
    IsVertexHom (scalarMap R S V) :=
  letI := restrictScalars R S V
  ⟨rfl, fun _ _ _ => rfl⟩

/-- The restriction of scalars does not change the parity projections. -/
theorem VertexSuperAlgebra.restrictScalars_map_proj [VertexSuperAlgebra S V] :
    letI := restrictScalars R S V
    ∀ (q : Parity) (a : V), scalarMap R S V (proj (𝕜 := R) q a) = proj (𝕜 := S) q (scalarMap R S V a) :=
  fun _ _ => rfl

/-- Restriction of scalars: a vertex algebra over `S` is one over `R`. -/
@[instance_reducible]
def VertexAlgebra.restrictScalars [VertexAlgebra S V] : VertexAlgebra R V where
  toVertexSuperAlgebra := VertexSuperAlgebra.restrictScalars R S V
  odd_eq_zero := VertexAlgebra.odd_eq_zero (𝕜 := S)

/-- The identity of `V` is a homomorphism from the algebra over `R` to the algebra over `S`. -/
theorem scalarMap_isVertexHom [VertexAlgebra S V] :
    letI := VertexAlgebra.restrictScalars R S V
    IsVertexHom (scalarMap R S V) := restrictScalars_isVertexHom R S V

end Restrict

/-! ### Linear maps on a space spanned by the range of a map -/

section Linear

variable {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S} {U V : Type*} [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module S V]

/-- Induction principle for a space spanned by the range of a map. -/
theorem span_range_induction {φ : U →ₛₗ[σ] V} (hs : Submodule.span S (Set.range φ) = ⊤)
    {p : V → Prop} (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (c : S) x, p x → p (c • x)) (hφ : ∀ u, p (φ u)) (x : V) : p x := by
  have hx : x ∈ Submodule.span S (Set.range φ) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨u, rfl⟩ := hy; exact hφ u
  | zero => exact h0
  | add y z _ _ hy hz => exact hadd y z hy hz
  | smul c y _ hy => exact hsmul c y hy

variable {φ : U →ₛₗ[σ] V} (hs : Submodule.span S (Set.range φ) = ⊤) {M : Type*} [AddCommGroup M] [Module S M]

include hs

/-- Two bilinear maps on a space spanned by the range of `φ` are equal if they agree on the range. -/
theorem bilinear_ext_of_spanning {f g : V →ₗ[S] V →ₗ[S] M} (h : ∀ u v, f (φ u) (φ v) = g (φ u) (φ v)) : f = g :=
  LinearMap.ext_on_range hs fun u => LinearMap.ext_on_range hs fun v => h u v

/-- Let `A j` and `B j` be linear maps on a space spanned by the range of `φ`, for `j ≥ 0`, and suppose that for every
vector `x` the terms `A j x` and `B j x` vanish for large `j`. If the sums over `j` of these terms are equal for all `x`
in the range of `φ`, then they are equal for all `x`. -/
theorem finiteSum_eq_of_spanning {A B : ℕ → V →ₗ[S] M} (hA : ∀ x, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → A j x = 0)
    (hB : ∀ x, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → B j x = 0)
    (h : ∀ u, finiteSum (fun j => A j (φ u)) = finiteSum fun j => B j (φ u)) (x : V) :
    finiteSum (fun j => A j x) = finiteSum fun j => B j x := by
  induction x using span_range_induction hs with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, finiteSum_add (hA x) (hA y), finiteSum_add (hB x) (hB y), hx, hy]
  | hsmul c x hx => simp only [map_smul, finiteSum_smul c (hA x), finiteSum_smul c (hB x), hx]
  | hφ u => exact h u

end Linear

/-! ### Maps with a spanning range -/

section Spanning

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  {U V : Type*} [AddCommGroup U] [Module R U] [VertexSuperAlgebra R U] [AddCommGroup V] [Module S V]

omit [Algebra ℚ S] in
theorem truncation_of_spanning {φ : U →ₛₗ[σ] V} (hs : Submodule.span S (Set.range φ) = ⊤)
    {P : ℤ → V →ₗ[S] V →ₗ[S] V}
    (hP : ∀ (n : ℤ) (a b : U), P n (φ a) (φ b) = φ (prod (𝕜 := R) n a b)) (a b : V) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → P n a b = 0 := by
  -- if `f n (φ u) = 0` for large `n`, for every `u`, then `f n x = 0` for large `n`, for every `x`
  have key (f : ℤ → V →ₗ[S] V) (h : ∀ u, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → f n (φ u) = 0) (x : V) :
      ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → f n x = 0 := by
    induction x using span_range_induction hs with
    | h0 => exact ⟨0, fun n _ => map_zero _⟩
    | hadd x y hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨M, hM⟩ := hy
      exact ⟨max N M, fun n hn => by rw [map_add, hN n (by omega), hM n (by omega), add_zero]⟩
    | hsmul c x hx =>
      obtain ⟨N, hN⟩ := hx
      exact ⟨N, fun n hn => by rw [map_smul, hN n hn, smul_zero]⟩
    | hφ u => exact h u
  refine key (fun n => (P n).flip b) (fun u => key (fun n => P n (φ u)) (fun v => ?_) b) a
  obtain ⟨N, hN⟩ := truncation (𝕜 := R) u v
  exact ⟨N, fun n hn => by rw [hP, hN n hn, map_zero]⟩

/-- **The Borcherds identity on a space that is spanned by the image of a vertex superalgebra**, for the vectors `π p a`
and `π q b` of the parities `p` and `q`. -/
theorem superBorcherds_of_spanning {φ : U →ₛₗ[σ] V} (hs : Submodule.span S (Set.range φ) = ⊤)
    {P : ℤ → V →ₗ[S] V →ₗ[S] V} (hP : ∀ (n : ℤ) (a b : U), P n (φ a) (φ b) = φ (prod (𝕜 := R) n a b))
    {π : Parity → V →ₗ[S] V} (hπ : ∀ (q : Parity) (u : U), π q (φ u) = φ (proj (𝕜 := R) q u)) (p q : Parity)
    (a b c : V) (m n k : ℤ) : finiteSum (borcherdsL P (π p a) (π q b) c m n k) =
      finiteSum (superBorcherdsR P (Parity.koszulSign S p q) (π p a) (π q b) c m n k) := by
  have hT := truncation_of_spanning hs hP
  have hL a b c := borcherdsL_eventually P hT (π p a) (π q b) c m n k
  have hR a b c := superBorcherdsR_eventually P hT (Parity.koszulSign S p q) (π p a) (π q b) c m n k
  -- the terms of the two sides as trilinear maps
  let A (j : ℕ) : V →ₗ[S] V →ₗ[S] V →ₗ[S] V :=
    genChoose (m : S) j • ((P (k + j)).compr₂ (P (m + n - j))).compl₁₂ (π p) (π q)
  let C : (V →ₗ[S] V) →ₗ[S] (V →ₗ[S] V) →ₗ[S] V →ₗ[S] V := LinearMap.llcomp S V V V
  let B (j : ℕ) : V →ₗ[S] V →ₗ[S] V →ₗ[S] V := ((-1 : S) ^ j * genChoose (k : S) j) •
    (C.compl₁₂ (P (m + k - j)) (P (n + j)) - (intSign S k * Parity.koszulSign S p q) •
      (C.compl₁₂ (P (n + k - j)) (P (m + j))).flip).compl₁₂ (π p) (π q)
  refine finiteSum_eq_of_spanning hs (A := fun j => ((A j).flip b).flip c) (B := fun j => ((B j).flip b).flip c)
    (hL · b c) (hR · b c) (fun u => ?_) a
  refine finiteSum_eq_of_spanning hs (A := fun j => (A j (φ u)).flip c) (B := fun j => (B j (φ u)).flip c)
    (hL _ · c) (hR _ · c) (fun v => ?_) b
  refine finiteSum_eq_of_spanning hs (A := fun j => A j (φ u) (φ v)) (B := fun j => B j (φ u) (φ v))
    (hL _ _) (hR _ _) (fun w => ?_) c
  -- the identity in `U`
  have h : φ (finiteSum (borcherdsL (prod (𝕜 := R)) (proj (𝕜 := R) p u) (proj (𝕜 := R) q v) w m n k)) =
      φ (finiteSum (superBorcherdsR (prod (𝕜 := R)) (Parity.koszulSign R p q) _ _ w m n k)) :=
    congrArg φ (borcherds w m n k (proj_self p u) (proj_self q v))
  rw [map_finiteSum_add φ (borcherdsL_eventually _ (truncation (𝕜 := R)) _ _ _ _ _ _),
    map_finiteSum_add φ (superBorcherdsR_eventually _ (truncation (𝕜 := R)) _ _ _ _ _ _ _)] at h
  simp only [map_borcherdsL fun n a b => (hP n a b).symm, map_superBorcherdsR fun n a b => (hP n a b).symm, ← hπ] at h
  exact h

/-- A vertex superalgebra structure on `V`, extended from `U` along the semilinear map `φ` with spanning range. The
products are `P n`, and the parity projections are `π q`. -/
@[instance_reducible]
def VertexSuperAlgebra.ofSpanning (φ : U →ₛₗ[σ] V) (hs : Submodule.span S (Set.range φ) = ⊤)
    (P : ℤ → V →ₗ[S] V →ₗ[S] V) (π : Parity → V →ₗ[S] V)
    (hP : ∀ (n : ℤ) (a b : U), P n (φ a) (φ b) = φ (prod (𝕜 := R) n a b))
    (hπ : ∀ (q : Parity) (u : U), π q (φ u) = φ (proj (𝕜 := R) q u)) : VertexSuperAlgebra S V where
  proj := π
  proj_add := LinearMap.congr_fun (f := π .even + π .odd) (g := .id) <| LinearMap.ext_on_range hs fun u => by
    rw [LinearMap.add_apply, hπ, hπ, ← map_add, proj_add, LinearMap.id_apply]
  proj_comp p q a := by
    split_ifs with h
    · subst h
      exact LinearMap.congr_fun (f := π p ∘ₗ π p) (LinearMap.ext_on_range hs fun u => by
        rw [LinearMap.comp_apply, hπ, hπ, proj_self]) a
    · exact LinearMap.congr_fun (f := π p ∘ₗ π q) (g := 0) (LinearMap.ext_on_range hs fun u => by
        rw [LinearMap.comp_apply, hπ, hπ, proj_ne p q h, map_zero, LinearMap.zero_apply]) a
  vac := φ (vac (𝕜 := R))
  proj_vac := by rw [hπ, proj_vac]
  T := (P (-2)).flip (φ (vac (𝕜 := R)))
  proj_T p := LinearMap.congr_fun (f := π p ∘ₗ (P (-2)).flip (φ (vac (𝕜 := R))))
    (g := (P (-2)).flip (φ (vac (𝕜 := R))) ∘ₗ π p) <| LinearMap.ext_on_range hs fun u => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, hP, hπ, prod_neg_two_vac, proj_T]
  T_vac := by rw [LinearMap.flip_apply, hP, prod_neg_two_vac, T_vac, map_zero]
  prod := P
  proj_prod n p q := LinearMap.congr_fun₂ (f := ((P n).compl₁₂ (π p) (π q)).compr₂ (π (p + q)))
    (g := (P n).compl₁₂ (π p) (π q)) <| bilinear_ext_of_spanning hs fun u v => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, hπ, hP, proj_prod]
  truncation := truncation_of_spanning hs hP
  vac_neg_one := LinearMap.congr_fun (g := .id) <| LinearMap.ext_on_range hs fun u => by
    rw [hP, vac_neg_one, LinearMap.id_apply]
  vac_prod_ne n b hn := LinearMap.congr_fun (g := 0) (LinearMap.ext_on_range hs fun u => by
    rw [hP, vac_prod_ne n u hn, map_zero, LinearMap.zero_apply]) b
  prod_vac_neg_one := LinearMap.congr_fun (f := (P (-1)).flip _) (g := .id) <| LinearMap.ext_on_range hs fun u => by
    rw [LinearMap.flip_apply, hP, prod_vac_neg_one, LinearMap.id_apply]
  prod_vac_nonneg n a hn := LinearMap.congr_fun (f := (P n).flip _) (g := 0) (LinearMap.ext_on_range hs fun u => by
    rw [LinearMap.flip_apply, hP, prod_vac_nonneg n u hn, map_zero, LinearMap.zero_apply]) a
  prod_T_left n := LinearMap.congr_fun₂ (f := P n ∘ₗ (P (-2)).flip (φ (vac (𝕜 := R)))) (g := -(n : S) • P (n - 1)) <|
    bilinear_ext_of_spanning hs fun u v => by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, hP, prod_neg_two_vac, prod_T_left,
        map_smulₛₗ, map_neg, map_intCast]
  T_prod n := LinearMap.congr_fun₂ (f := (P n).compr₂ ((P (-2)).flip (φ (vac (𝕜 := R)))))
    (g := P n ∘ₗ (P (-2)).flip (φ (vac (𝕜 := R))) + (P n).compl₂ ((P (-2)).flip (φ (vac (𝕜 := R))))) <|
    bilinear_ext_of_spanning hs fun u v => by
      simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
        LinearMap.flip_apply, hP, prod_neg_two_vac, T_prod, map_add]
  borcherds {p q a b} c m n k ha hb := by
    have h := superBorcherds_of_spanning hs hP hπ p q a b c m n k
    rwa [ha, hb] at h

/-- The map along which the structure is extended is a homomorphism. -/
theorem VertexSuperAlgebra.ofSpanning_isVertexHom (φ : U →ₛₗ[σ] V) (hs : Submodule.span S (Set.range φ) = ⊤)
    (P : ℤ → V →ₗ[S] V →ₗ[S] V) (π : Parity → V →ₗ[S] V)
    (hP : ∀ (n : ℤ) (a b : U), P n (φ a) (φ b) = φ (prod (𝕜 := R) n a b))
    (hπ : ∀ (q : Parity) (u : U), π q (φ u) = φ (proj (𝕜 := R) q u)) :
    letI := ofSpanning φ hs P π hP hπ
    IsVertexHom φ :=
  letI := ofSpanning φ hs P π hP hπ
  ⟨rfl, fun n a b => (hP n a b).symm⟩

/-- The map along which the structure is extended preserves the parity. -/
theorem VertexSuperAlgebra.ofSpanning_map_proj (φ : U →ₛₗ[σ] V) (hs : Submodule.span S (Set.range φ) = ⊤)
    (P : ℤ → V →ₗ[S] V →ₗ[S] V) (π : Parity → V →ₗ[S] V)
    (hP : ∀ (n : ℤ) (a b : U), P n (φ a) (φ b) = φ (prod (𝕜 := R) n a b))
    (hπ : ∀ (q : Parity) (u : U), π q (φ u) = φ (proj (𝕜 := R) q u)) :
    letI := ofSpanning φ hs P π hP hπ
    ∀ (q : Parity) (u : U), φ (proj (𝕜 := R) q u) = proj (𝕜 := S) q (φ u) := fun q u => (hπ q u).symm

/-- A linear map out of a spanning image is a homomorphism if it is one on the image. -/
theorem isVertexHom_of_spanning [VertexSuperAlgebra S V] {φ : U →ₛₗ[σ] V}
    (hs : Submodule.span S (Set.range φ) = ⊤) (hφ : IsVertexHom φ) {W : Type*} [AddCommGroup W]
    [Module S W] [VertexSuperAlgebra S W] {χ : V →ₗ[S] W}
    (hvac : χ (φ (vac (𝕜 := R))) = vac (𝕜 := S))
    (hprod : ∀ (n : ℤ) (a b : U),
      χ (φ (prod (𝕜 := R) n a b)) = prod (𝕜 := S) n (χ (φ a)) (χ (φ b))) : IsVertexHom χ where
  map_vac := by rw [← hφ.map_vac, hvac]
  map_prod n := LinearMap.congr_fun₂ (f := (prod (𝕜 := S) n).compr₂ χ) (g := (prod (𝕜 := S) n).compl₁₂ χ χ) <|
    bilinear_ext_of_spanning hs fun u v => by
      rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, ← hφ.map_prod, hprod]

end Spanning

/-! ### Maps with a spanning range, without odd vectors -/

section SpanningEven

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  {U V : Type*} [AddCommGroup U] [Module R U] [VertexAlgebra R U] [AddCommGroup V] [Module S V]

theorem borcherds_of_spanning {φ : U →ₛₗ[σ] V} (hs : Submodule.span S (Set.range φ) = ⊤)
    {P : ℤ → V →ₗ[S] V →ₗ[S] V}
    (hP : ∀ (n : ℤ) (a b : U), P n (φ a) (φ b) = φ (prod (𝕜 := R) n a b)) (a b c : V) (m n k : ℤ) :
    finiteSum (borcherdsL P a b c m n k) = finiteSum (borcherdsR P a b c m n k) := by
  have h := superBorcherds_of_spanning hs hP (π := evenProj S V)
    (fun q u => by rw [proj_eq_evenProj, map_evenProj]) .even .even a b c m n k
  rwa [Parity.koszulSign_even_left, superBorcherdsR_one] at h

/-- A vertex algebra structure on `V`, extended from `U` along a semilinear map with spanning
range. -/
@[instance_reducible]
def VertexAlgebra.ofSpanning (φ : U →ₛₗ[σ] V) (hs : Submodule.span S (Set.range φ) = ⊤)
    (P : ℤ → V →ₗ[S] V →ₗ[S] V)
    (hP : ∀ (n : ℤ) (a b : U), P n (φ a) (φ b) = φ (prod (𝕜 := R) n a b)) : VertexAlgebra S V where
  toVertexSuperAlgebra := VertexSuperAlgebra.ofSpanning φ hs P (evenProj S V) hP fun q u => by
    rw [proj_eq_evenProj, map_evenProj]
  odd_eq_zero _ := rfl

theorem VertexAlgebra.ofSpanning_isVertexHom (φ : U →ₛₗ[σ] V) (hs : Submodule.span S (Set.range φ) = ⊤)
    (P : ℤ → V →ₗ[S] V →ₗ[S] V)
    (hP : ∀ (n : ℤ) (a b : U), P n (φ a) (φ b) = φ (prod (𝕜 := R) n a b)) :
    letI := ofSpanning φ hs P hP
    IsVertexHom φ :=
  letI := ofSpanning φ hs P hP
  ⟨rfl, fun n a b => (hP n a b).symm⟩

end SpanningEven

/-! ### Isomorphisms -/

section Equiv

variable (R V W : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexSuperAlgebra R V] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- An isomorphism of vertex superalgebras: a linear equivalence that preserves the vacuum and all products. As in
`IsVertexHom`, the definition says nothing about the parity, which is no condition for algebras without odd vectors. -/
structure VertexAlgEquiv extends V ≃ₗ[R] W where
  /-- The vacuum is preserved. -/
  map_vac' : toFun (vac (𝕜 := R)) = vac (𝕜 := R)
  /-- The products are preserved. -/
  map_prod' : ∀ (n : ℤ) (a b : V),
    toFun (prod (𝕜 := R) n a b) = prod (𝕜 := R) n (toFun a) (toFun b)

namespace VertexAlgEquiv

variable {R V W}
variable {U : Type*} [AddCommGroup U] [Module R U] [VertexSuperAlgebra R U]

instance : CoeFun (VertexAlgEquiv R V W) fun _ => V → W := ⟨fun e => e.toLinearEquiv⟩

theorem isVertexHom (e : VertexAlgEquiv R V W) :
    IsVertexHom (e.toLinearEquiv : V →ₗ[R] W) := ⟨e.map_vac', e.map_prod'⟩

/-- The homomorphism that underlies an isomorphism, if it preserves the parity. -/
def superHom (e : VertexAlgEquiv R V W)
    (hp : ∀ (q : Parity) (a : V), e (proj (𝕜 := R) q a) = proj (𝕜 := R) q (e a)) : VertexAlgHom R V W :=
  e.isVertexHom.toSuperHom hp

/-- The homomorphism `e.superHom hp` has the values of `e`. -/
@[simp] theorem superHom_apply (e : VertexAlgEquiv R V W)
    (hp : ∀ (q : Parity) (a : V), e (proj (𝕜 := R) q a) = proj (𝕜 := R) q (e a)) (a : V) :
    e.superHom hp a = e a := rfl

/-- The inverse isomorphism. -/
def symm (e : VertexAlgEquiv R V W) : VertexAlgEquiv R W V where
  toLinearEquiv := e.toLinearEquiv.symm
  map_vac' := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm _) = e.toLinearEquiv _
    rw [LinearEquiv.apply_symm_apply]; exact e.map_vac'.symm)
  map_prod' n a b := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm _) =
      e.toLinearEquiv (prod (𝕜 := R) n (e.toLinearEquiv.symm a) (e.toLinearEquiv.symm b))
    rw [LinearEquiv.apply_symm_apply]
    have h := e.map_prod' n (e.toLinearEquiv.symm a) (e.toLinearEquiv.symm b)
    refine Eq.trans ?_ h.symm
    change _ = prod (𝕜 := R) n (e.toLinearEquiv (e.toLinearEquiv.symm a))
      (e.toLinearEquiv (e.toLinearEquiv.symm b))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

@[simp] theorem apply_symm_apply (e : VertexAlgEquiv R V W) (b : W) : e (e.symm b) = b :=
  e.toLinearEquiv.apply_symm_apply b

@[simp] theorem symm_apply_apply (e : VertexAlgEquiv R V W) (a : V) : e.symm (e a) = a :=
  e.toLinearEquiv.symm_apply_apply a

/-- If an isomorphism preserves the parity, then so does its inverse. -/
theorem symm_proj (e : VertexAlgEquiv R V W)
    (hp : ∀ (q : Parity) (a : V), e (proj (𝕜 := R) q a) = proj (𝕜 := R) q (e a)) (q : Parity) (b : W) :
    e.symm (proj (𝕜 := R) q b) = proj (𝕜 := R) q (e.symm b) := by
  rw [← e.symm_apply_apply (proj (𝕜 := R) q (e.symm b)), hp, e.apply_symm_apply]

/-- Composition of isomorphisms. -/
def trans (e : VertexAlgEquiv R V W) (f : VertexAlgEquiv R W U) : VertexAlgEquiv R V U where
  toLinearEquiv := e.toLinearEquiv.trans f.toLinearEquiv
  map_vac' := (congrArg f.toLinearEquiv e.map_vac').trans f.map_vac'
  map_prod' n a b := (congrArg f.toLinearEquiv (e.map_prod' n a b)).trans (f.map_prod' n _ _)

/-- The values of a composition of isomorphisms. -/
theorem trans_apply (e : VertexAlgEquiv R V W) (f : VertexAlgEquiv R W U) (x : V) : e.trans f x = f (e x) := rfl

/-- Two homomorphisms that are inverse to each other give an isomorphism. -/
def ofHoms (f : VertexAlgHom R V W) (g : VertexAlgHom R W V) (hgf : ∀ a, g (f a) = a)
    (hfg : ∀ b, f (g b) = b) : VertexAlgEquiv R V W where
  toLinearEquiv := LinearEquiv.ofLinearMap f.toLinearMap g.toLinearMap (LinearMap.ext hfg)
    (LinearMap.ext hgf)
  map_vac' := f.map_vac
  map_prod' := f.map_prod

@[simp] theorem ofHoms_apply (f : VertexAlgHom R V W) (g : VertexAlgHom R W V)
    (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b) (a : V) :
    ofHoms f g hgf hfg a = f a := rfl

/-- **A homomorphism `f` whose square is the parity automorphism** is an isomorphism. Its inverse is the composition of
`f` with the parity automorphism. If there are odd vectors, then `f` has the order four. -/
def ofSquareEqParity (f : VertexAlgHom R V V) (h : ∀ a, f (f a) = proj (𝕜 := R) .even a - proj (𝕜 := R) .odd a) :
    VertexAlgEquiv R V V :=
  ofHoms f (f.comp (VertexAlgebraTools.signTwistHom R V .odd))
    (fun a => by
      change f (VertexAlgebraTools.signTwist .odd (f a)) = a
      rw [VertexAlgebraTools.map_signTwist, h, ← VertexAlgebraTools.signTwist_odd, VertexAlgebraTools.signTwist_self])
    (fun a => by
      change f (f (VertexAlgebraTools.signTwist .odd a)) = a
      rw [h, ← VertexAlgebraTools.signTwist_odd, VertexAlgebraTools.signTwist_self])

/-- The isomorphism is `f`. -/
@[simp] theorem ofSquareEqParity_apply (f : VertexAlgHom R V V)
    (h : ∀ a, f (f a) = proj (𝕜 := R) .even a - proj (𝕜 := R) .odd a) (a : V) : ofSquareEqParity f h a = f a := rfl

/-- The inverse is the composition of `f` with the parity automorphism. -/
theorem ofSquareEqParity_symm_apply (f : VertexAlgHom R V V)
    (h : ∀ a, f (f a) = proj (𝕜 := R) .even a - proj (𝕜 := R) .odd a) (a : V) :
    (ofSquareEqParity f h).symm a = f (proj (𝕜 := R) .even a - proj (𝕜 := R) .odd a) :=
  congrArg f (VertexAlgebraTools.signTwist_odd a)

/-- The underlying homomorphism, for algebras without odd vectors. -/
def hom [AllEven R V] [AllEven R W] (e : VertexAlgEquiv R V W) : VertexAlgHom R V W := e.isVertexHom.toHom

/-- The homomorphism `e.hom` has the values of `e`. -/
@[simp] theorem hom_apply [AllEven R V] [AllEven R W] (e : VertexAlgEquiv R V W) (a : V) : e.hom a = e a := rfl

end VertexAlgEquiv

end Equiv

end VertexAlgebraTools
