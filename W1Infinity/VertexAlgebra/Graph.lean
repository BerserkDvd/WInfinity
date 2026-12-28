module

public import W1Infinity.VertexAlgebra.Transfer
public import W1Infinity.VertexAlgebra.Words
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Products of vertex algebras, and homomorphisms as graphs

The product `V × W` of two vertex algebras is a vertex algebra. A subspace of `V × W` that is
closed under all products, contains the vacuum, and is the graph of a function is the graph of a
homomorphism (`IsGraph.hom`). Two applications:

* `homOfPoles`: a vertex algebra with a basis of ordered creation words is presented by its
  singular products. A family in another vertex algebra with the same singular products
  extends uniquely to a homomorphism.
* the construction of homomorphisms by comparing vacuum expectation values, in
  `W1Infinity.VertexAlgebra.Radical`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexAlgebra R V] [AddCommGroup W] [Module R W] [VertexAlgebra R W]

variable (R V W) in
/-- The componentwise `n`-th product on `V × W`. -/
def pairProd (n : ℤ) : (V × W) →ₗ[R] (V × W) →ₗ[R] (V × W) :=
  LinearMap.mk₂ R (fun x y => (prod (𝕜 := R) n x.1 y.1, prod (𝕜 := R) n x.2 y.2))
    (fun x y z => by simp) (fun c x y => by simp) (fun x y z => by simp) (fun c x y => by simp)

@[simp] theorem pairProd_apply (n : ℤ) (x y : V × W) :
    pairProd R V W n x y = (prod (𝕜 := R) n x.1 y.1, prod (𝕜 := R) n x.2 y.2) := rfl

theorem pairProd_truncation (x y : V × W) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → pairProd R V W n x y = 0 := by
  obtain ⟨N, hN⟩ := truncation (𝕜 := R) x.1 y.1
  obtain ⟨M, hM⟩ := truncation (𝕜 := R) x.2 y.2
  exact ⟨max N M, fun n hn => by
    rw [pairProd_apply, hN n (by omega), hM n (by omega)]; rfl⟩

/-- The product of two even vertex algebras. -/
instance instVertexAlgebraProd : VertexAlgebra R (V × W) where
  proj := evenProj R (V × W)
  proj_add a := by simp
  proj_comp p q a := by cases p <;> cases q <;> simp
  vac := (vac (𝕜 := R), vac (𝕜 := R))
  proj_vac := rfl
  T := LinearMap.prodMap (T (𝕜 := R)) (T (𝕜 := R))
  proj_T p a := by
    cases p
    · rfl
    · exact (map_zero (LinearMap.prodMap (T (𝕜 := R)) (T (𝕜 := R)))).symm
  T_vac := Prod.ext T_vac T_vac
  prod := pairProd R V W
  proj_prod n p q a b := by
    cases p <;> cases q <;>
      simp only [evenProj_even, evenProj_odd, map_zero, LinearMap.zero_apply]
    rfl
  truncation := pairProd_truncation
  vac_neg_one b := Prod.ext (vac_neg_one b.1) (vac_neg_one b.2)
  vac_prod_ne n b hn := Prod.ext (vac_prod_ne n b.1 hn) (vac_prod_ne n b.2 hn)
  prod_vac_neg_one a := Prod.ext (prod_vac_neg_one a.1) (prod_vac_neg_one a.2)
  prod_vac_nonneg n a hn := Prod.ext (prod_vac_nonneg n a.1 hn) (prod_vac_nonneg n a.2 hn)
  prod_T_left n a b := Prod.ext (prod_T_left n a.1 b.1) (prod_T_left n a.2 b.2)
  T_prod n a b := Prod.ext (T_prod n a.1 b.1) (T_prod n a.2 b.2)
  borcherds {p q a b} c m n k ha hb := by
    cases p with
    | odd =>
      have h0 : a = 0 := ha.symm
      subst h0
      simp only [map_zero, LinearMap.zero_apply, smul_zero, sub_self, finiteSum_zero]
    | even =>
      simp only [Parity.koszulSign_even_left, mul_one]
      change finiteSum (borcherdsL (pairProd R V W) a b c m n k) =
        finiteSum (borcherdsR (pairProd R V W) a b c m n k)
      have hL := borcherdsL_eventually (pairProd R V W) pairProd_truncation a b c m n k
      have hR := borcherdsR_eventually (pairProd R V W) pairProd_truncation a b c m n k
      have h1 := borcherds (𝕜 := R) (p := Parity.even) (q := Parity.even) c.1 m n k
        (VertexAlgebra.proj_even_eq a.1) (VertexAlgebra.proj_even_eq b.1)
      have h2 := borcherds (𝕜 := R) (p := Parity.even) (q := Parity.even) c.2 m n k
        (VertexAlgebra.proj_even_eq a.2) (VertexAlgebra.proj_even_eq b.2)
      simp only [Parity.koszulSign_even_left, mul_one] at h1 h2
      refine Prod.ext ?_ ?_
      · have e1 := map_finiteSum_add (LinearMap.fst R V W) hL
        have e2 := map_finiteSum_add (LinearMap.fst R V W) hR
        exact e1.trans (h1.trans e2.symm)
      · have e1 := map_finiteSum_add (LinearMap.snd R V W) hL
        have e2 := map_finiteSum_add (LinearMap.snd R V W) hR
        exact e1.trans (h2.trans e2.symm)
  odd_eq_zero _ := rfl

@[simp] theorem prod_pair (n : ℤ) (x y : V × W) :
    prod (𝕜 := R) n x y = (prod (𝕜 := R) n x.1 y.1, prod (𝕜 := R) n x.2 y.2) := rfl

theorem vac_pair : vac (𝕜 := R) (V := V × W) = (vac (𝕜 := R), vac (𝕜 := R)) := rfl

theorem T_pair (x : V × W) : T (𝕜 := R) x = (T (𝕜 := R) x.1, T (𝕜 := R) x.2) := rfl

variable (R V W) in
theorem isVertexHom_fst : IsVertexHom (LinearMap.fst R V W) := ⟨rfl, fun _ _ _ => rfl⟩

variable (R V W) in
theorem isVertexHom_snd : IsVertexHom (LinearMap.snd R V W) := ⟨rfl, fun _ _ _ => rfl⟩

/-! ### Graphs -/

section Graph

/-- A subspace of `V × W` closed under products and containing the vacuum, whose first projection
is onto and which contains no nonzero `(0, w)`, is the graph of a homomorphism `V → W`. -/
structure IsGraph (E : Submodule R (V × W)) : Prop where
  vac_mem : vac (𝕜 := R) (V := V × W) ∈ E
  prod_mem : ∀ (n : ℤ) (x y : V × W), x ∈ E → y ∈ E → prod (𝕜 := R) n x y ∈ E
  surj : ∀ x : V, ∃ y : W, (x, y) ∈ E
  zero : ∀ y : W, ((0 : V), y) ∈ E → y = 0

namespace IsGraph

variable {E : Submodule R (V × W)} (h : IsGraph E)
include h

theorem unique {x : V} {y z : W} (hy : (x, y) ∈ E) (hz : (x, z) ∈ E) : y = z := by
  have h1 := E.sub_mem hy hz
  rw [Prod.mk_sub_mk, sub_self] at h1
  exact sub_eq_zero.mp (h.zero _ h1)

/-- The function whose graph is `E`. -/
def fn (x : V) : W := Classical.choose (h.surj x)

theorem fn_mem (x : V) : (x, h.fn x) ∈ E := Classical.choose_spec (h.surj x)

theorem fn_eq {x : V} {y : W} (hy : (x, y) ∈ E) : h.fn x = y := h.unique (h.fn_mem x) hy

/-- The linear map whose graph is `E`. -/
def linear : V →ₗ[R] W where
  toFun := h.fn
  map_add' x y := h.fn_eq (E.add_mem (h.fn_mem x) (h.fn_mem y))
  map_smul' c x := h.fn_eq (E.smul_mem c (h.fn_mem x))

theorem linear_isVertexHom : IsVertexHom h.linear :=
  ⟨h.fn_eq h.vac_mem, fun n x y => h.fn_eq (h.prod_mem n _ _ (h.fn_mem x) (h.fn_mem y))⟩

/-- The homomorphism whose graph is `E`. -/
def hom : VertexAlgHom R V W := h.linear_isVertexHom.toHom

theorem hom_eq {x : V} {y : W} (hy : (x, y) ∈ E) : h.hom x = y := h.fn_eq hy

theorem hom_mem (x : V) : (x, h.hom x) ∈ E := h.fn_mem x

end IsGraph

end Graph

/-! ### Presentation by singular products -/

section Presentation

variable {ι : Type*}

theorem modeWord_pair (g : ι → V) (g' : ι → W) (l : List (ι × ℕ)) :
    modeWord R (fun i => (g i, g' i)) l = (modeWord R g l, modeWord R g' l) := by
  refine Prod.ext ?_ ?_
  · exact (isVertexHom_fst R V W).map_modeWord _ _
  · exact (isVertexHom_snd R V W).map_modeWord _ _

theorem derivWord_pair (g : ι → V) (g' : ι → W) (l : List (ι × ℕ)) :
    derivWord R (fun i => (g i, g' i)) l = (derivWord R g l, derivWord R g' l) := by
  refine Prod.ext ?_ ?_
  · exact (isVertexHom_fst R V W).map_derivWord _ _
  · exact (isVertexHom_snd R V W).map_derivWord _ _

variable {β : Type*} {g : ι → V} {g' : ι → W} {deg : ι → ℕ}

/-- **Presentation theorem.** Let `V` have a basis of words `derivWord g (L b)`, where `L b` runs
through one ordering of every finite multiset of letters. If the family `g'` in `W` satisfies the
same expressions for the singular products as `g`, then there is a homomorphism `V → W` with
`g i ↦ g' i`. The hypothesis `hpole` states the equality of the singular products by requiring
that the pairs `(g i, g' i)` satisfy the pole bound in `V × W`. -/
theorem isGraph_of_poles (B : Module.Basis β R V) (L : β → List (ι × ℕ))
    (hB : ∀ b, B b = derivWord R g (L b)) (hL : ∀ l, ∃ b, (L b).Perm l)
    (hpole : PoleBound R (fun i => (g i, g' i)) deg) :
    IsGraph (allWords R fun i => (g i, g' i)) := by
  -- every word is a combination of the ordered words
  have hsort : allWords R (fun i => (g i, g' i)) ≤
      Submodule.span R (Set.range fun b => derivWord R (fun i => (g i, g' i)) (L b)) := by
    intro x hx
    obtain ⟨d, hd⟩ := exists_wordSpan deg hx
    have h1 := hpole.wordSpan_le_sorted (fun l => L (Classical.choose (hL l)))
      (fun l => Classical.choose_spec (hL l)) d hd
    refine Submodule.span_le.mpr ?_ h1
    rintro y ⟨l, _, rfl⟩
    rw [modeWord_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  refine ⟨vac_mem_allWords _, fun n x y hx hy => hpole.allWords_prod_mem hx hy n, fun x => ?_,
    fun y hy => ?_⟩
  · have hx : x ∈ Submodule.span R (Set.range B) := B.mem_span x
    induction hx using Submodule.span_induction with
    | zero => exact ⟨0, zero_mem _⟩
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      refine ⟨derivWord R g' (L b), ?_⟩
      rw [hB, ← derivWord_pair, derivWord_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | add x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, add_mem hu hv⟩
    | smul c x _ hx =>
      obtain ⟨u, hu⟩ := hx
      exact ⟨c • u, Submodule.smul_mem _ c hu⟩
  · obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (hsort hy)
    have h1 : (Finsupp.linearCombination R B) c = 0 := by
      have h2 := congrArg Prod.fst hc
      rw [Finsupp.linearCombination_apply]
      rw [Finsupp.sum, Prod.fst_sum] at h2
      refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h2
      rw [derivWord_pair]
      exact congrArg (c b • ·) (hB b)
    have h3 : c = 0 := by
      have := B.linearIndependent
      rw [linearIndependent_iff] at this
      exact this c h1
    rw [h3, Finsupp.sum_zero_index] at hc
    exact (congrArg Prod.snd hc).symm

/-- The homomorphism of the presentation theorem `isGraph_of_poles`. -/
def homOfPoles (B : Module.Basis β R V) (L : β → List (ι × ℕ))
    (hB : ∀ b, B b = derivWord R g (L b)) (hL : ∀ l, ∃ b, (L b).Perm l)
    (hpole : PoleBound R (fun i => (g i, g' i)) deg) : VertexAlgHom R V W :=
  (isGraph_of_poles B L hB hL hpole).hom

theorem homOfPoles_gen (B : Module.Basis β R V) (L : β → List (ι × ℕ))
    (hB : ∀ b, B b = derivWord R g (L b)) (hL : ∀ l, ∃ b, (L b).Perm l)
    (hpole : PoleBound R (fun i => (g i, g' i)) deg) (i : ι) :
    homOfPoles B L hB hL hpole (g i) = g' i :=
  (isGraph_of_poles B L hB hL hpole).hom_eq (gen_mem_allWords (fun i => (g i, g' i)) i)

end Presentation

end W1Infinity
