module

public import VertexAlgebraTools.Basic.WeightedWords
public import VertexAlgebraTools.Constructions.Transfer

/-!
# Bounded sequences in a filtered vertex superalgebra

Let `V` be a vertex superalgebra over `R` with an increasing filtration `F n`, `n ∈ ℤ`, such that `F n = 0` for `n < 0`
and `x₍ₖ₎y ∈ F(m + n - k - 1)` for `x ∈ F m`, `y ∈ F n` (`VertexFiltration`). An example is the filtration by the
conformal weight. Let every `F n` contain the even and the odd part of each of its vectors
(`VertexFiltration.IsGraded`). The families `(xⱼ)` of vectors of `V`, indexed by a set `J`, which are contained in some
`F n`, form a vertex superalgebra over the ring of functions `J → R`, with the products of `V` in each component
(`BoundedSeq`). The bound is needed because `x₍ₖ₎y = 0` has to hold for large `k`, uniformly in `j`. If `V` has no odd
vectors, the condition on the parity holds for every filtration, and the bounded families form a vertex algebra.

* The evaluation at `j` is a homomorphism (`BoundedSeq.eval_isVertexHom`), and a sequence is determined by its values
  (`BoundedSeq.ext`). So an identity between bounded families holds if it holds in every component.
* The evaluation at `j` of a creation word in the families `gᵢ` is the word in their members with the index `j`
  (`BoundedSeq.modeWord_apply`).
* If every vector lies in some `F n`, the map from a vector to the constant family is a homomorphism
  (`BoundedSeq.const_isVertexHom`).
* The words of weight at most `n` in generators with a bound for all singular products form such a filtration
  (`VertexFiltration.ofWords`, and `VertexFiltration.ofHomogeneousWords` for generators that are even or odd).

*Proof of the Borcherds identity.* For `x ∈ F m` and `y ∈ F n` the product `x₍ₖ₎y` vanishes for `k ≥ m + n`. So the
sums in the identity for three bounded families have only finitely many terms, with a bound for their number that does
not depend on `j`. Hence the evaluation at `j` commutes with the sums, and the identity for the families follows from
the identity for their members.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable (R V : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-- An increasing filtration of a vertex superalgebra that behaves like the filtration by the conformal weight. -/
structure VertexFiltration where
  /-- The subspace of the vectors of weight at most `n`. -/
  F : ℤ → Submodule R V
  /-- The filtration is increasing. -/
  mono : Monotone F
  /-- There are no vectors of negative weight. -/
  neg : ∀ n < 0, F n = ⊥
  /-- The vacuum has the weight zero. -/
  vac_mem : vac (𝕜 := R) ∈ F 0
  /-- The weights of products. -/
  prod_mem : ∀ {m n : ℤ} {x y : V} (k : ℤ), x ∈ F m → y ∈ F n → prod (𝕜 := R) k x y ∈ F (m + n - k - 1)

variable {R V}

namespace VertexFiltration

/-- The translation operator raises the weight by one, because `Tx = x₍₋₂₎|0⟩`. -/
theorem T_mem (Φ : VertexFiltration R V) {n : ℤ} {x : V} (hx : x ∈ Φ.F n) : T (𝕜 := R) x ∈ Φ.F (n + 1) := by
  have h := Φ.prod_mem (-2) hx Φ.vac_mem
  rwa [prod_neg_two_vac, show n + 0 - -2 - 1 = n + 1 by omega] at h

/-- The products `x₍ₖ₎y` of vectors of weight at most `m` and `n` vanish for `k ≥ m + n`. -/
theorem prod_eq_zero (Φ : VertexFiltration R V) {m n k : ℤ} (hk : m + n ≤ k) {x y : V} (hx : x ∈ Φ.F m)
    (hy : y ∈ Φ.F n) : prod (𝕜 := R) k x y = 0 := by
  have h := Φ.prod_mem k hx hy
  rwa [Φ.neg _ (by omega), Submodule.mem_bot] at h

/-- **The filtration is compatible with the parity**: every subspace contains the even and the odd part of each of its
vectors. -/
class IsGraded (Φ : VertexFiltration R V) : Prop where
  /-- The even and the odd part of a vector have at most its weight. -/
  proj_mem : ∀ (q : Parity) {n : ℤ} {x : V}, x ∈ Φ.F n → proj (𝕜 := R) q x ∈ Φ.F n

/-- In an algebra without odd vectors every filtration is compatible with the parity. -/
instance {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] (Φ : VertexFiltration R V) : Φ.IsGraded where
  proj_mem q n x hx := by
    cases q
    · rwa [VertexAlgebra.proj_even_eq]
    · rw [VertexAlgebra.odd_eq_zero]; exact zero_mem _

/-- The words of weight at most `n` in a family of even and odd generators with a bound for all singular products. -/
def ofHomogeneousWords {ι : Type*} (g : ι → V) (wt : ι → ℕ) (hb : ∀ Δ, WtBound R g wt Δ)
    (hg : ∀ i, IsHomogeneous R (g i)) : VertexFiltration R V where
  F n := wtSpan R g wt n n.toNat
  mono _ _ h := wtSpan_mono h (Int.toNat_le_toNat h)
  neg _ hn := wtSpan_neg hn
  vac_mem := vac_mem_wtSpan le_rfl
  prod_mem k hx hy := wtSpan_le_weight (Int.self_le_toNat _) ((hb _).prod_mem_of_homogeneous hg le_rfl hx hy k)

/-- The filtration by words in even and odd generators is compatible with the parity. -/
instance {ι : Type*} (g : ι → V) (wt : ι → ℕ) (hb : ∀ Δ, WtBound R g wt Δ) (hg : ∀ i, IsHomogeneous R (g i)) :
    (ofHomogeneousWords g wt hb hg).IsGraded where
  proj_mem q _ _ hx := proj_mem_wtSpan hg q hx

/-- The words of weight at most `n` in a family of generators with a bound for all singular products, in an algebra
without odd vectors. -/
def ofWords {R V ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexAlgebra R V] (g : ι → V) (wt : ι → ℕ) (hb : ∀ Δ, WtBound R g wt Δ) : VertexFiltration R V :=
  ofHomogeneousWords g wt hb fun _ => isHomogeneous_of_vertexAlgebra _

end VertexFiltration

variable (Φ : VertexFiltration R V) (J : Type*)

/-- The families of vectors of bounded weight. -/
def BoundedSeq : Submodule (J → R) (J → V) where
  carrier := {x | ∃ n : ℤ, ∀ j, x j ∈ Φ.F n}
  zero_mem' := ⟨0, fun _ => zero_mem _⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, fun j => add_mem (Φ.mono (le_max_left _ _) (hm j)) (Φ.mono (le_max_right _ _) (hn j))⟩
  smul_mem' := by
    rintro c x ⟨n, hn⟩
    exact ⟨n, fun j => Submodule.smul_mem _ _ (hn j)⟩

namespace BoundedSeq

variable {Φ J}

/-- Two families with the same members are equal. -/
@[ext] theorem ext {x y : BoundedSeq Φ J} (h : ∀ j, x.1 j = y.1 j) : x = y := Subtype.ext (funext h)

/-- The member with the index `j`, as a map that is semilinear over the evaluation of functions at `j`. -/
def eval (j : J) : BoundedSeq Φ J →ₛₗ[Pi.evalRingHom (fun _ : J => R) j] V where
  toFun x := x.1 j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of the evaluation at `j` is the member with the index `j`. -/
theorem eval_apply (j : J) (x : BoundedSeq Φ J) : eval (Φ := Φ) j x = x.1 j := rfl

/-- A family belongs to `BoundedSeq` if and only if there is a common bound for the weights of its members. -/
theorem mem_iff {x : J → V} : x ∈ BoundedSeq Φ J ↔ ∃ n : ℤ, ∀ j, x j ∈ Φ.F n := Iff.rfl

/-- The family `x` as an element of `BoundedSeq`, where `n` is a bound for the weights of its members. -/
def mk (x : J → V) (n : ℤ) (h : ∀ j, x j ∈ Φ.F n) : BoundedSeq Φ J := ⟨x, n, h⟩

/-- The members of the family `mk x n h` are the vectors `x j`. -/
@[simp] theorem mk_apply (x : J → V) (n : ℤ) (h : ∀ j, x j ∈ Φ.F n) (j : J) : (mk x n h).1 j = x j := rfl

/-- The members of the zero family are zero. -/
@[simp] theorem zero_apply (j : J) : (0 : BoundedSeq Φ J).1 j = 0 := rfl

/-- The sum of two families is computed in each component. -/
@[simp] theorem add_apply (x y : BoundedSeq Φ J) (j : J) : (x + y).1 j = x.1 j + y.1 j := rfl

/-- The negative of a family is computed in each component. -/
@[simp] theorem neg_apply (x : BoundedSeq Φ J) (j : J) : (-x).1 j = -x.1 j := rfl

/-- The difference of two families is computed in each component. -/
@[simp] theorem sub_apply (x y : BoundedSeq Φ J) (j : J) : (x - y).1 j = x.1 j - y.1 j := rfl

/-- The scalars are functions of the index: the member with the index `j` is multiplied by the value at `j`. -/
@[simp] theorem smul_apply (c : J → R) (x : BoundedSeq Φ J) (j : J) : (c • x).1 j = c j • x.1 j := rfl

/-- Finite sums of families are computed in each component. -/
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (x : ι → BoundedSeq Φ J) (j : J) :
    (∑ i ∈ s, x i).1 j = ∑ i ∈ s, (x i).1 j := map_sum (eval (Φ := Φ) j) x s

/-- The sums of eventually vanishing sequences of families are computed in each component. -/
theorem finiteSum_apply {x : ℕ → BoundedSeq Φ J} (h : ∃ N : ℕ, ∀ i : ℕ, N ≤ i → x i = 0) (j : J) :
    (finiteSum x).1 j = finiteSum fun i => (x i).1 j := map_finiteSum_add (eval (Φ := Φ) j) h

/-! ### The structure of a vertex superalgebra -/

/-- The `n`-th product of bounded families, computed in each component. -/
def seqProd (n : ℤ) : BoundedSeq Φ J →ₗ[J → R] BoundedSeq Φ J →ₗ[J → R] BoundedSeq Φ J :=
  LinearMap.mk₂ (J → R)
    (fun x y => ⟨fun j => prod (𝕜 := R) n (x.1 j) (y.1 j), by
      obtain ⟨k, hk⟩ := x.2
      obtain ⟨l, hl⟩ := y.2
      exact ⟨k + l - n - 1, fun j => Φ.prod_mem n (hk j) (hl j)⟩⟩)
    (fun x y z => ext fun j => LinearMap.map_add₂ _ (x.1 j) (y.1 j) (z.1 j))
    (fun c x y => ext fun j => LinearMap.map_smul₂ _ (c j) (x.1 j) (y.1 j))
    (fun x y z => ext fun j => map_add _ (y.1 j) (z.1 j))
    (fun c x y => ext fun j => map_smul _ (c j) (y.1 j))

/-- The translation operator on bounded families, computed in each component. -/
def seqT : BoundedSeq Φ J →ₗ[J → R] BoundedSeq Φ J where
  toFun x := ⟨fun j => T (𝕜 := R) (x.1 j), by
    obtain ⟨n, hn⟩ := x.2
    exact ⟨n + 1, fun j => Φ.T_mem (hn j)⟩⟩
  map_add' x y := ext fun j => map_add _ (x.1 j) (y.1 j)
  map_smul' c x := ext fun j => map_smul _ (c j) (x.1 j)

/-- The evaluation at `j` carries the products of families to the products of `V`. -/
theorem eval_seqProd (n : ℤ) (x y : BoundedSeq Φ J) (j : J) :
    eval (Φ := Φ) j (seqProd (Φ := Φ) n x y) = prod (𝕜 := R) n (eval (Φ := Φ) j x) (eval (Φ := Φ) j y) := rfl

/-- The `n`-th product of two bounded families vanishes for large `n`, because the bound for `n` is the same for all
components. -/
theorem seqProd_truncation (x y : BoundedSeq Φ J) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → seqProd (Φ := Φ) n x y = 0 := by
  obtain ⟨k, hk⟩ := x.2
  obtain ⟨l, hl⟩ := y.2
  exact ⟨(k + l).toNat, fun n hn => ext fun j => Φ.prod_eq_zero (by omega) (hk j) (hl j)⟩

section Super

variable [Φ.IsGraded]

/-- The even or the odd part of a bounded family, computed in each component. -/
def seqProj (q : Parity) : BoundedSeq Φ J →ₗ[J → R] BoundedSeq Φ J where
  toFun x := ⟨fun j => proj (𝕜 := R) q (x.1 j), x.2.imp fun _ hn j => VertexFiltration.IsGraded.proj_mem q (hn j)⟩
  map_add' x y := ext fun j => map_add _ (x.1 j) (y.1 j)
  map_smul' c x := ext fun j => map_smul _ (c j) (x.1 j)

/-- The Borcherds identity for bounded families that are even or odd. It holds in each component, and there is a common
bound for the number of terms of the sums in all components. -/
theorem seqProd_superBorcherds {p q : Parity} {a b : BoundedSeq Φ J} (c : BoundedSeq Φ J) (m n k : ℤ)
    (ha : seqProj (Φ := Φ) p a = a) (hb : seqProj (Φ := Φ) q b = b) :
    finiteSum (borcherdsL (seqProd (Φ := Φ)) a b c m n k) =
      finiteSum (superBorcherdsR (seqProd (Φ := Φ)) (Parity.koszulSign (J → R) p q) a b c m n k) := by
  refine ext fun j => ?_
  have hP (n : ℤ) (x y : BoundedSeq Φ J) := eval_seqProd n x y j
  have hT := seqProd_truncation (Φ := Φ) (J := J)
  rw [finiteSum_apply (borcherdsL_eventually (seqProd (Φ := Φ)) hT a b c m n k),
    finiteSum_apply (superBorcherdsR_eventually (seqProd (Φ := Φ)) hT _ a b c m n k)]
  simp only [← eval_apply, map_borcherdsL hP, map_superBorcherdsR hP]
  exact borcherds (𝕜 := R) (eval (Φ := Φ) j c) m n k (congrArg (eval (Φ := Φ) j) ha) (congrArg (eval (Φ := Φ) j) hb)

/-- **The vertex superalgebra of bounded families.** -/
instance : VertexSuperAlgebra (J → R) (BoundedSeq Φ J) where
  proj := seqProj
  proj_add a := ext fun j => proj_add (a.1 j)
  proj_comp p q a := ext fun j => (proj_comp p q (a.1 j)).trans (by split_ifs <;> rfl)
  vac := ⟨fun _ => vac (𝕜 := R), 0, fun _ => Φ.vac_mem⟩
  proj_vac := ext fun _ => proj_vac
  T := seqT
  proj_T p a := ext fun j => proj_T p (a.1 j)
  T_vac := ext fun _ => T_vac
  prod := seqProd
  proj_prod n p q a b := ext fun j => proj_prod n p q (a.1 j) (b.1 j)
  truncation := seqProd_truncation
  vac_neg_one b := ext fun j => vac_neg_one (b.1 j)
  vac_prod_ne n b hn := ext fun j => vac_prod_ne n (b.1 j) hn
  prod_vac_neg_one a := ext fun j => prod_vac_neg_one (a.1 j)
  prod_vac_nonneg n a hn := ext fun j => prod_vac_nonneg n (a.1 j) hn
  prod_T_left n a b := ext fun j => prod_T_left n (a.1 j) (b.1 j)
  T_prod n a b := ext fun j => T_prod n (a.1 j) (b.1 j)
  borcherds := seqProd_superBorcherds

/-- The even and the odd part of a family are computed in each component. -/
@[simp] theorem proj_apply (q : Parity) (x : BoundedSeq Φ J) (j : J) :
    (proj (𝕜 := J → R) q x).1 j = proj (𝕜 := R) q (x.1 j) := rfl

/-- The products are computed in each component. -/
@[simp] theorem prod_apply (n : ℤ) (x y : BoundedSeq Φ J) (j : J) :
    (prod (𝕜 := J → R) n x y).1 j = prod (𝕜 := R) n (x.1 j) (y.1 j) := rfl

/-- The vacuum is the constant family. -/
@[simp] theorem vac_apply (j : J) : (vac (𝕜 := J → R) (V := BoundedSeq Φ J)).1 j = vac (𝕜 := R) := rfl

/-- The translation operator is computed in each component. -/
@[simp] theorem T_apply (x : BoundedSeq Φ J) (j : J) : (T (𝕜 := J → R) x).1 j = T (𝕜 := R) (x.1 j) := rfl

/-- The evaluation at `j` is a homomorphism. -/
theorem eval_isVertexHom (j : J) : IsVertexHom (eval (Φ := Φ) j) :=
  ⟨vac_apply (Φ := Φ) j, fun n x y => prod_apply n x y j⟩

/-- The powers of the translation operator are computed in each component. -/
@[simp] theorem iterate_T_apply (r : ℕ) (x : BoundedSeq Φ J) (j : J) :
    (((T (𝕜 := J → R))^[r]) x).1 j = ((T (𝕜 := R))^[r]) (x.1 j) := (eval_isVertexHom (Φ := Φ) j).map_iter_T r x

/-- The members of a creation word in the families `gᵢ` are the creation words in their members. -/
@[simp] theorem modeWord_apply {ι : Type*} (g : ι → BoundedSeq Φ J) (l : List (ι × ℕ)) (j : J) :
    (modeWord (J → R) g l).1 j = modeWord R (fun i => (g i).1 j) l := (eval_isVertexHom (Φ := Φ) j).map_modeWord g l

end Super

/-! ### Algebras without odd vectors -/

section Even

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {Φ : VertexFiltration R V}

/-- **The vertex algebra of bounded families**, for algebras without odd vectors. -/
instance : VertexAlgebra (J → R) (BoundedSeq Φ J) where
  odd_eq_zero x := ext fun j => VertexAlgebra.odd_eq_zero (x.1 j)

instance : AllEven (J → R) (BoundedSeq Φ J) := ⟨fun x => ext fun j => VertexAlgebra.odd_eq_zero (x.1 j)⟩

/-- The Borcherds identity for bounded families, for algebras without odd vectors. -/
theorem seqProd_borcherds (a b c : BoundedSeq Φ J) (m n k : ℤ) :
    finiteSum (borcherdsL (seqProd (Φ := Φ)) a b c m n k) = finiteSum (borcherdsR (seqProd (Φ := Φ)) a b c m n k) := by
  rw [← superBorcherdsR_one]
  exact seqProd_superBorcherds (p := .even) (q := .even) c m n k (VertexAlgebra.proj_even_eq a)
    (VertexAlgebra.proj_even_eq b)

end Even

/-! ### Constant families -/

/-- The constant family with the member `v`. The hypothesis says that every vector lies in some `F n`. The map is
semilinear over the ring homomorphism `R → (J → R)` which sends a scalar to the constant function. -/
def const (h : ∀ v : V, ∃ n : ℤ, v ∈ Φ.F n) : V →ₛₗ[Pi.constRingHom J R] BoundedSeq Φ J where
  toFun v := ⟨fun _ => v, (h v).imp fun _ hn _ => hn⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- All members of the constant family are equal to `v`. -/
@[simp] theorem const_apply (h : ∀ v : V, ∃ n : ℤ, v ∈ Φ.F n) (v : V) (j : J) :
    (const (J := J) h v).1 j = v := rfl

/-- The map from a vector to the constant family is a homomorphism. -/
theorem const_isVertexHom [Φ.IsGraded] (h : ∀ v : V, ∃ n : ℤ, v ∈ Φ.F n) : IsVertexHom (const (J := J) h) :=
  ⟨rfl, fun _ _ _ => rfl⟩

end BoundedSeq

end VertexAlgebraTools
