# Correspondence: main fragments ↔ Rocq

This file maps every unit of `main-fragments/` that the Rocq development
implements to the declarations that encode it, gives the exact hypotheses of
each theorem, and records the representation choices and readings that apply.
The [coverage table](#coverage) at the end lists every unit of
`main-fragments/` with its status; `tools/rocq-check.py sources` checks that
it lists every unit once and that its implemented labels are exactly those
`SoCal/Index.v` indexes.

Names: a result's declaration is its label with `:` and `-` read as `_`
(`lem:progress-core` is `lem_progress_core`); further declarations for the
same label add a suffix naming the part, judgment form or variant. The
prefixes `lem_`, `thm_`, `cor_` are used for nothing else. The header of
`SoCal/Index.v` states the convention, lists the results stated by
declarations that do not spell their label, and the definitions stated by a
relation together with a function or decision procedure.

## Navigating this file

This file is the current reference for the Rocq development. Its development
history (the sections headed "(milestone N)" and readings 15–768) is in
[`CORRESPONDENCE-HISTORY.md`](CORRESPONDENCE-HISTORY.md); every citation of a
reading or milestone below links there.

| question | where to look |
|---|---|
| **Where is the result?** From a LaTeX label to its Rocq declarations | the [coverage table](#coverage): search for the label (`thm:type-safety`) or the fragment's file (`results/thm-type-safety`); its last column names the declarations. `SoCal/Index.v` lists the same declarations under the label, and [`MODULES.md`](MODULES.md) says what each module holds. |
| **What is proved?** The exact contract: hypotheses, judgment forms, which declaration is the paper's statement and which are parts or variants | the coverage row, then the [results table](#results) (with exact statements for the foundational results) and the readings a row cites |
| **How is it represented?** What a definition is in Rocq, and the choices that affect how a statement reads | [representation at a glance](#representation-at-a-glance), then [conventions](#conventions), [grammar and definitions](#grammar-and-definitions) (readings 1–14) and [representation decisions](#representation-decisions) |
| **Why, and when?** The audit record behind a row | the history file, at the reading or milestone the row cites |

[Status labels](#status-labels) explains **K** (kernel-checked) and **M**
(read side by side with the document).

Readings 1–14 below cover the foundations: grammar, cursors, the store, and
traversals. The [correspondence history](CORRESPONDENCE-HISTORY.md) contains
readings 15–768 with anchors of the form `#reading-N`. The coverage table
states the current contracts and links to their supporting readings.

## Status labels

| label | meaning |
|---|---|
| **K** | Kernel-checked: the Rocq proof is compiled, re-checked by `rocqchk`, and closed under the global context. |
| **M** | Manually reviewed correspondence: the Rocq statement or definition was read against the TeX side by side. Every implemented unit was read again against the final document in a full audit of all 265 units. |
| **D** | Deferred adequacy obligation: a fact the document asserts or the encoding relies on that is stated here but not yet proved. |
| **U** | Unimplemented. |

Two different things are checked, and neither implies the other:
- **Axiom closure** (**K**). "Closed under the global context" means the proof
  uses no axiom, no `Parameter` and no admitted lemma, transitively. It says
  nothing about the theorem's **hypotheses**: a theorem `WfDecl DD → … → P`
  is closed whether or not `WfDecl DD` is the right hypothesis.
- **Justified hypotheses** (**M**). Every hypothesis of a theorem must be one
  the document's statement has (or a definition-level condition the document
  imposes, such as a judgment's convention), and every conclusion must be one
  it draws. That is established only by reading the statements side by side,
  as the sections below record, and is what review rounds test.

A compiled declaration with a similar name is not evidence of correspondence.
Every **K** below is paired with an **M** for the statement.

## Conventions

- Field indices `j` are one-based, as in the document. Lists are zero-based, so
  the `j`-th field type `τ'_j` of a vector `τs` is `τs !! (j - 1)`, and every
  definition that reads a field asks `1 ≤ j`.
- The declarations `dd⃗` are an explicit parameter `DD : Decls` of every
  definition that reads them. Results that need well-formedness take
  `WfDecl DD` (or only its item 1, `NamesUnique DD`) as an explicit hypothesis.
  No foundational result (readings 1–14, the results table) needs more than
  it states.
- A partial function of the document is a relation in Rocq (`TypeOfField`,
  `TypeAt`), or a function into `option` (`proj`, `root_at`). Functionality,
  definedness and domain are separate theorems.

## Representation at a glance

The choices that most affect how a Rocq statement reads against the document.
Each links to the reading that records it.

- **Partial functions are relations.** `TypeOfField`, `TypeAt` and resolution
  are relations with separate functionality and definedness theorems, or
  `option`-valued functions with definedness theorems (`proj`, `root_at`); see
  [partial operations](#representation-decisions). Resolution
  `M(L^{R.π})` is the relation `MRes`, separate from the exact lookup
  `M !! L^ρ`, and is functional because of atom uniqueness
  ([reading 24](CORRESPONDENCE-HISTORY.md#reading-24)).
- **Allocation families are partial and possibly infinite.** A started
  allocation entry holds `Path → option Atom`, compared pointwise (`FamEq`),
  never by equality; totality on `paths(τ_R)` is the separate condition
  `AOfSort`, and finite maps are an executable refinement (`SoCal.FinEnvs`)
  ([reading 20](CORRESPONDENCE-HISTORY.md#reading-20), [the D6 audit](CORRESPONDENCE-HISTORY.md#d6-audit)).
- **Derivations are data.** Typing and traversal derivations are explicit
  trees of rule instances with a validity relation (`TValid`, `Valid`), proved
  equivalent in derivability to the inductive judgments (`Typing`, `VWF`); the
  results that read nodes are stated on trees. Traversals: `VWF_iff_tree`
  ([reading 14](#reading-14), [representation decisions](#representation-decisions));
  typing: `Typing_iff_tree` ([milestone 4](CORRESPONDENCE-HISTORY.md#milestone-4),
  [reading 72](CORRESPONDENCE-HISTORY.md#reading-72)).
- **Configuration well-formedness** `CfgWF` is cfgwf:wfdecl, cfgwf:tcfun and an
  existential witness; `CfgWFAt` names the witness ([reading 88](CORRESPONDENCE-HISTORY.md#reading-88)).
- **The dynamic semantics is the relation `Step`.** Binders are opened
  lexically, and a rule applies only where its where-block's operations are
  defined: a repeated substitution-domain name gives no step (the author's
  decisions, readings [753](CORRESPONDENCE-HISTORY.md#reading-753)–[758](CORRESPONDENCE-HISTORY.md#reading-758)). D-Let-Val
  and D-Case substitute with the representative `osub`
  ([reading 113](CORRESPONDENCE-HISTORY.md#reading-113), [reading 757](CORRESPONDENCE-HISTORY.md#reading-757)). The
  comparison relations `StepTx` (textual renaming) and `StepFM` (first-match
  repeated names) take the same steps from every well-formed configuration
  (`StepTx`: [reading 650](CORRESPONDENCE-HISTORY.md#reading-650); `StepFM`: readings [658](CORRESPONDENCE-HISTORY.md#reading-658)–[659](CORRESPONDENCE-HISTORY.md#reading-659)); they are not
  the document's relation.
- **Scope of the substitution results.** lem:subst-val and lem:rename-var are
  proved on typing trees, node for node ([reading 111](CORRESPONDENCE-HISTORY.md#reading-111));
  lem:subst-loc is the single-root substitution `L^R ↦ L'^{R'.π'}` under its
  seven conditions ([readings 138–139](CORRESPONDENCE-HISTORY.md#reading-138)); def:locsubst's
  actions at any number of roots are separate ([reading 745](CORRESPONDENCE-HISTORY.md#reading-745)).
- **Scope of the preservation results.** Each case lemma
  (lem:preservation-lv, -lr, -ls, -lt, -lf, -la, -ca, -dc, -ap, -le) is stated
  at a general rooted derivation `D_step` under the common contract `PresHyps`
  ([reading 375](CORRESPONDENCE-HISTORY.md#reading-375)); lem:preservation-core assembles them over
  evaluation contexts ([milestone 73](CORRESPONDENCE-HISTORY.md#milestone-73)); thm:preservation
  needs only `CfgWF` and the actual step ([reading 639](CORRESPONDENCE-HISTORY.md#reading-639)).

## Grammar and definitions

| unit | label | Rocq | file | status |
|---|---|---|---|---|
| (base sorts) | def:base-sorts | `Con`, `Ty`, `Var` (records over `nat`); `EqDecision`, `Countable`, `Infinite` instances | Base | K (instances), M |
| def-region-location-sorts | def:region-location-sorts | `Atom`, `Region`; `exists_fresh_name` | Base | K, M |
| gr-datadecl | gr:datadecl | `DataDecl` (`dname`, `dctors`), `Decls` | Base | M |
| def-ctors-typeoffield | def:ctors-typeoffield | `InCtors` (`(K τs) ∈ Ctors(τ)`), `TypeOfField` | Base | M |
| def-packs | def:packs | `Packs` | Base | M |
| def-wfdecl | def:wfdecl | `WfDecl` with fields `wf_names_unique` (`NamesUnique`), `wf_complete`, `wf_ordered`, `wf_acyclic`, `wf_inhabited`; `Declared` | Base | M |
| def-factored | def:factored | `InFac` (`(K,j) ∈ Fac(τ)`); `InSelf` (self-recursive field, not a document notation) | Regions | M |
| gr-paths-positions | gr:paths-positions | `Key` (`kcon`, `kidx`), `Path` (`list Key`), `Pos`, `Loc`, `loc_root` (`L^R`), `pos_extend` (`ρ.π'`) | Regions | M |
| def-cell-address | def:cell-address | `Addr` (`addr_pos`, `addr_idx`) | Regions | M |
| gr-concrete-locations | gr:concrete-locations | `cursor` (`CMk i s`, `cur_idx`, `cur_sub`), `IsCursor` (`c ∈ LayoutCursor(τ)`) | Cursors | M |
| def-pathsof | def:pathsof | `PathOf`; `paths_of` (computed) | Cursors, Layout | M; finiteness K (D1) |
| def-typeat | def:typeat | `TypeAt`; `type_at` (computed) | Cursors, Layout | M |
| def-cursor-ops | def:cursor-ops | `tag_next`, `replace`, `proj` (`c↓π`), `root_at` (`c(π)`), `cell` (`ρ[c]`) | Cursors | M |
| def-zerocursor | def:zerocursor | `IsZeroCursor`; `zero_cursor` (computed) | Cursors, Layout | M; existence K (D2) |
| gr-writelog-* | gr:writelog | `Event`, `Store` (a list of events), `snoc`, `addrs`, `addrs_set`, `WriteOnce`, `WLog` | Store | M |
| def-storeview | def:storeview | `Lookup`, `TagAt` (`S(ρ)(i) = K`), `written_at` (`dom(S(ρ))`), `Stamp`, `cells` (`Cells`), `max_idx` (`MaxIdx`, in `Z`); `store_dom` (`dom S`); `store_map` (derived view) | Store, StoreView | M |
| (lem:vwf-fun (2)'s hypothesis) | — | `Extends` | Store | M |
| rule-vwfdata | rule:vwfdata | `VWF` (the rule as stated); `vinst`, `vtree`, `InstOK`, `premises`, `Valid` (derivations) | Traversal | M |
| sec-vwf-derived-views-intro | (conventions) | `io_in_sort`, `io_out_sort` (fields of `InstOK`), and the two `IsCursor` premises of `VWF_data` | Traversal | M |
| def-derivation | def:derivation | traversals: `vtree`, `subtrees`, `vconcl`; node occurrences: `rtree`, `NodeAddr`, `subtree_at`, `IsNode`, `vt_at`; typing derivations: `rtree TLabel`, `TValid`, `Derives`, `judg_theta`, `tconcl` | Traversal, Deriv, Typing | M |
| gr-locatedtypes-scheme | gr:locatedtypes | `LTy`, `Scheme` (`sch_quant : list (Atom * Region)`), `sch_quant_locs` | Syntax | M |
| gr-locexpr | gr:locexpr | `LocExpr`: `LStart`, `LAdvTags`, `LAfter`, `LAdvField` | Syntax | M |
| gr-termgrammar | gr:termgrammar | `Val` (`VVar`, `VLoc`), `Expr`, `Pat` (`PClause`), `Expr_ind'` | Syntax | M |
| gr-functiondecl, gr-program-top | gr:functiondecl, gr:program-top | `FunDecl`, `Top` | Syntax | M |
| def-function-lookup | def:function-lookup | `FunctionLookup` (definite description), `FunNamesUnique`, `function_lookup` (computed) | Syntax | M |
| gr-evalctx, def-evalfocus | gr:evalctx, def:evalfocus | `Ctx`, `fill`, `ctx_comp`, `ctx_depth`, `max_ctx`, `focus` | Syntax | M |
| def-region-typing-environment(-order) | def:region-typing-environment, def:region-typing-environment-order | `Theta` (`gmap Region Ty`), `ThetaExt` | Envs | M |
| gr-env-core | gr:environments-core | `TEnv`, `LocSet` (for `Σ`, `N`, `U`), `CEnv` | Envs | M |
| gr-env-regiontyped, gr-env-ap | gr:environments-regiontyped, gr:environments-ap | `AEnv`, `AState` (`Unstarted`, `Started f`), `Family` (`Path → option Atom`); `AShape`, `AOfSort`; `FamEq`, `AStateEq`, `AEnvEq`; finite refinement `FinFamily`, `FinAState`, `FinAEnv`, `aenv_of_fin` | Envs, FinEnvs | M |
| def-aenv | def:aenv-core | `Observe`, `ObsAgree`, `APositions`, `observe`; `a_insert`, `a_remove`, `a_start`, `a_point`, `a_desc` with `fam_const`, `fam_point`, `fam_desc`, `Desc`; finite `fin_observe`, `fin_insert`, `fin_remove`, `fin_start`, `fin_point`, `fin_desc` | Decide, Envs, FinEnvs | M |
| gr-env-menv | gr:environments-menv | `MEnv`, `MKeysTyped`, `MAtomsUnique`, `MWF` | Envs, Resolve | M |
| def-mresolve, def-allocpos | def:mresolve, def:allocpos | `MRes`, `AllocPos`, `alloc_positions` (computed) | Resolve | M |
| gr-environments-stor | — | `RuntimeStoreWF` | StoreView | M |
| def-fresh-core | def:fresh-core | `Name`, `Fresh`, `expr_names`, `pat_names`, `scheme_names`, `fundecl_names`, `top_names`, `theta_names`, `tenv_names`, `locset_names`, `cenv_names`, `astate_names`, `aenv_names` (finite environments), `menv_names`, `store_names`; `expr_binders`, `expr_fv`, `expr_calls`; `FamOcc`, `AStateOcc`, `AEnvOcc`, `AFresh` (production environments) | Names | M |
| def-readset | def:readset | `reads` | Traversal | M |

### Readings

1. <a id="reading-1"></a>**Name sorts.** Each sort is its own record over `nat`. The sorts are
   distinct types, each countably infinite with decidable equality.
   `exists_fresh_name` gives, for any finite set (`gset`) of names of an
   infinite sort, a name outside it. Freshness against a configuration and an
   expression will be stated against a finite set computed from them. That set
   is not defined yet. (Since [milestone 8](CORRESPONDENCE-HISTORY.md#milestone-8)
   it is: a transition's freshness is `FreshForTransition`, def:fresh-dynamic,
   and supplies exist by `fresh_picks_exist`.)
2. <a id="reading-2"></a>**`Ctors(τ)`** is read off every declaration named `τ`. Item 1 of `⊢data`
   makes that one declaration.
3. <a id="reading-3"></a>**`TypeOfField(K, j) = τ'`** holds when some `(K τs) ∈ Ctors(τ)` gives
   `τs_j = τ'` (`1 ≤ j`), and `τ` **and** `τs` are the only declaring type and
   field vector of `K`. The document's definite description says "for the
   unique `τ` declaring `K`". Where `K` has two field vectors (excluded by item
   1, which forbids a constructor name twice even within one declaration), the
   relation is undefined rather than many-valued. It is functional with no
   hypothesis (`TypeOfField_functional`), and defined at every declared field
   index under item 1 (`TypeOfField_exists`). The Lean development reads it the
   same way.
4. <a id="reading-4"></a>**`⊢data`** has five fields, in the document's order:
   - Item 1 is `NoDup` of the declared datatype names and `NoDup` of the
     constructor names of all entries of all declarations. That is exactly "no
     two constructor entries, in one declaration or in two, share a name" (the
     section introduction's phrasing). The "exactly one declaration" of item 1
     asks for existence only of constructors that appear, which is vacuous.
   - Item 2 quantifies over every field type of every entry.
   - Item 3 is stated with one-based indices: some `m ≤ n` with the fields
     `1..m` not of type `τ` and the fields `m+1..n` of type `τ`, where `τ` is
     the declaration's name.
   - Item 4 says `▷`'s transitive closure (std++'s `tc`) is irreflexive, i.e. `▷`
     has no cycle. Finiteness, which the document also invokes, holds because
     `dd⃗` is a list.
   - Item 5 says every declaration has a constructor.

   `Packs_acyclic_of_rank` (a rank every `▷`-edge decreases) is a sufficient
   condition for item 4, used by the examples.
5. <a id="reading-5"></a>**Factored versus self-recursive fields.** `InFac τ (K,j)` is the
   document's `(K,j) ∈ Fac(τ)`. `InSelf τ (K,j)` names the other case (`τs_j =
   τ`). `field_factored_or_self` shows that every declared index is one of the
   two, and `InFac_InSelf_disjoint` that no index is both, under item 1.
   Acyclicity concerns `▷`, whose edges exclude self-recursive fields. Ordinary
   self recursion (`Tree`'s `Node`, `Nat`'s `Succ` in the examples) is no
   cycle.
6. <a id="reading-6"></a>**`paths(τ)`, `typeAt`, `LayoutCursor(τ)`, `zeroCursor(τ)`** are inductive
   predicates: the least relations closed under the defining equations. They
   need no termination argument. The document defines them by recursion that
   terminates because `▷` is acyclic and finite. The two readings agree: see
   [D1–D3](#d1d3-well-founded-factoring-paths-and-the-zero-cursor) below. The
   side condition of `typeAt`'s second clause (a factored position of `τ`) is
   a premise of `TypeAt_cons`.
7. <a id="reading-7"></a>**`IsCursor`.** A derivation of `IsCursor DD τ (CMk i s)` carries a field-type
   function `fty : Key → Ty` with `TypeOfField(K,j) = fty (K,j)` at every key
   present. The sub-cursor at each key is in `LayoutCursor(fty κ)`. The
   domain of `s` is exactly `Fac(τ)` ("one entry at each key of `Fac(τ)` and
   no other key"). Since `TypeOfField` is functional, `fty` is determined at
   every key present. It is a witness, not extra data the document lacks.
8. <a id="reading-8"></a>**Cursor operations.**
   - `proj` returns `option cursor`, defined exactly at `paths(τ)` for a cursor
     of `τ` (`proj_defined_iff`).
   - `root_at c π`, the document's `c(π)`, is `cur_idx <$> proj c π`.
   - `tag_next` is total.
   - `replace` is total on the representation: it inserts `g` at `κ`. The
     document's signature asks `c : LayoutCursor(τ)`, `κ ∈ Fac(τ)` and
     `g : LayoutCursor(TypeOfField κ)`. Under those conditions the key is
     already present (`IsCursor_dom`), so the operation replaces it, and the
     result is a cursor of `τ` (`replace_IsCursor`). Results quantify over
     exactly those conditions.
   - `cell ρ c = ρ[c(ε)]` (`cell_root_at`).
9. <a id="reading-9"></a>**The zero cursor** is the predicate `IsZeroCursor DD τ c`, the defining
   equation as an inductive. `IsZeroCursor_iff` is the document's
   characterization ("the cursor with 0 at every path"), and
   `IsZeroCursor_unique` gives uniqueness. Existence, at every type, is
   `zero_cursor_spec` (D2).
10. <a id="reading-10"></a>**The store** is the list of its events in order (`Store := list (Addr *
    Con)`); `ε` is `[]` and `S · w` is `snoc S a K = S ++ [(a, K)]`. Order and
    multiplicity are kept: two events at one address are two entries, whatever
    their tags. `addrs S` is the list of event addresses (membership is the
    document's `a ∈ addrs(S)`; `addrs_set` is the derived finite set).
    `WLog W S` is the write-log judgment `S : WLog(W)` at a permitted-position
    predicate `W`: condition 1 (`∀ e ∈ S, W (pos of e)`) and condition 2
    (`WriteOnce S`, `NoDup (addrs S)`). The two characterizations the document
    states after the definition are `WLog_nil` and `WLog_snoc`, and prefix
    inheritance is `WLog_app_l`.
11. <a id="reading-11"></a>**The lookup `S(ρ)(i) = K`.** def:storeview introduces this notation
    "where `S` satisfies condition 2"; elsewhere it is undefined. `Lookup S ρ i
    K` is its right-hand side, `∃ n, S_n = (ρ[i], K)`, for any store, and
    `TagAt S ρ i K := WriteOnce S ∧ Lookup S ρ i K` is the notation itself,
    defined exactly where the document defines it. VWF-Data's tag-read premise
    is `TagAt`. Consequences: no traversal reads a store that writes an address
    twice (example `ex_dup_rejected`), and lem:vwf-fun's hypotheses that `S`
    (part 1) or `S'` (part 2) satisfy condition 2 are exactly what makes the
    tag reads defined, as the document's proof of part 2 says ("so the
    hypothesis's own tag reads are defined"). The Lean development reads the
    premise as `Lookup` without condition 2; on write-once stores the two
    coincide. **This reading is a decision for review.**
12. <a id="reading-12"></a>**`dom(S(ρ))`**, the written indices at `ρ`, is `written_at S ρ`, for any
    store (`written_at_spec`: `i ∈ written_at S ρ ↔ ρ[i] ∈ addrs S`).
    **`stamp_S(a) = n`** is `Stamp S a n`; stamps are unique under condition 2
    (`Stamp_unique`). `Cells(S) = |S|` is `cells` and `MaxIdx(ρ, S)` is
    `max_idx`, an integer, `-1` exactly where nothing is written at `ρ`
    (`max_idx_empty_iff`); both read the events alone. `dom S =
    AllocatedPositions(M)` is `store_dom`, which reads `M` and not `S`
    (`store_dom_indep`): it is **not** the set of written positions, and an
    allocated position with no event is in it (`allocated_unwritten`,
    example `ex_store_view`).
13. <a id="reading-13"></a>**Extension** (lem:vwf-fun (2)): "`S'` extends `S` only at addresses `S`
    leaves unwritten" is `Extends S S' := ∃ T, S' = S ++ T ∧ ∀ e ∈ T, e.1 ∉
    addrs S`, as the document's proof reads it: events are added after the
    last, none is rewritten, and every added address is new to `S`. Condition
    2 of `S'` is a separate hypothesis, as in the lemma.
14. <a id="reading-14"></a>**VWF-Data** is encoded twice and the two are proved equivalent
    (`VWF_iff_tree`):
    - `VWF DD St ρ c τ c'` is the rule as the document writes it, an inductive
      judgment whose premises range over `1 ≤ j ≤ m` and `1 ≤ k ≤ p`, with the
      sequences `d`, `g`, `f` as functions on indices and `τf j`, `cj j` naming
      `τ'_j` and `d_{j-1}↓(K,j)`;
    - `Valid DD St t` says that `t : vtree` is a derivation of the judgment
      `vconcl t` at the store `St` (see the next section).

    Both carry the judgment's convention that the input and the end cursor are
    members of `LayoutCursor(τ)` (sec-vwf-derived-views-intro: "Both `c` and
    `c'` are members of `LayoutCursor(τ)`, the judgment's own type index"), at
    every node. Factored fields are traversed in declaration order at
    `ρ.(K,j)` from `d_{j-1}↓(K,j)` at type `τ'_j`, each followed by
    `d_j = d_{j-1}[(K,j) := g_j]`; then `f_0 = tagNext(d_m)`; then the `p`
    self-recursive traversals at `ρ` and `τ`, from `f_{k-1}` to `f_k`. The
    rule reads `τ'_j` for `j ≤ m` as written; the projection premise
    `d_{j-1}↓(K,j)` being defined forces `(K,j) ∈ Fac(τ)`.

## Representation decisions

**Cursors and their equality.** A cursor is `CMk (i : nat) (s : gmap Key cursor)`,
a nested inductive through std++'s finite map. `gmap` is canonical: two maps
with the same lookups are equal (`map_eq`, axiom-free). So:

- A cursor has no entry order and no duplicate keys to observe. An
  association-list representation would need a sortedness invariant to avoid
  both; this one needs none.
- Leibniz equality of cursors is the document's equality, the same root index
  and the same entry at every key (`cursor_eq_iff`, **K**). No setoid is
  involved, so every operation respects equality trivially and no theorem
  needs restating up to an equivalence.
- For cursors of one sort, equality is also equality of the observation
  `c(π)` at every path (`IsCursor_ext`, **K**). This is how the document's
  "the cursor with 0 at every path" defines the zero cursor.

The Lean development represents sub-cursors as a function `Key → Option
Cursor`, whose extensional equality needs function extensionality. The finite
map avoids that axiom.

**Finite maps and sets versus predicates.** Finite data whose identity is a
set or a map (a cursor's entries, the finite sets of names freshness is checked
against, read sets) is a `gmap`/`gset`: canonical, decidable and
Leibniz-extensional without axioms. Relations the document defines by rules or
by reading the declarations (`Ctors`, `TypeOfField`, `Fac`, `▷`, `paths`,
`typeAt`, `LayoutCursor`) are predicates. Results relate predicates by `↔`,
never by equality of predicates, which would need propositional and
functional extensionality.

**The store is not a map.** The store is an ordered list of events (reading
10): it keeps event order (stamps), and it keeps a repeated address as two
events, which a map would merge. The finite-map view `store_map` is derived
from the list and agrees with it only on write-once stores
(`store_map_spec`, `store_map_Lookup`); `ex_dup_rejected` exhibits a store
with a duplicate write whose map view equals that of a store without it. (M1's
plan to represent the store as a `gmap` is withdrawn.) The environments of the
typing judgment are finite maps and sets (milestone [3](CORRESPONDENCE-HISTORY.md#milestone-3), readings [19](CORRESPONDENCE-HISTORY.md#reading-19)–[24](CORRESPONDENCE-HISTORY.md#reading-24)).

**Derivations: what a derivation is, and when two are equal.** def:derivation
makes a derivation a finite tree of rule instances, each premise that is a
judgment concluded by one child. For traversals the representation is that
tree, as plain data:
- `vinst` is one VWF-Data rule instance with every datum the rule names:
  `ρ`, the root index `i` and the entries `CF` of the input cursor `⟨i⟩ CF`,
  `τ`, the constructor `K` read, the declared field vector `τ⃗'`, `n`, `m`,
  `p`, and the sequences `d_0..d_m`, `g_1..g_m`, `f_0..f_p`. The root
  tag-read address is `ρ[i]` and its tag is `K`; each node's position, input
  cursor, datatype and end cursor (`f_p`) are fields or read off fields
  (`vi_concl`). The factored/self-recursive split is `m` and `p`.
- `vtree` is a node, `VNode r kids`: the instance `r` and its children, the
  `m` factored premise derivations followed by the `p` self-recursive ones, in
  the rule's order; each child's own instance gives its position (`ρ.(K,j)` or
  `ρ`). There are no other nodes: no chain or bookkeeping node stands between
  a VWF-Data instance and its premises.
- `Valid DD St t` holds when every node's instance satisfies the rule's
  non-judgment premises at the store `St` (`InstOK`), its children conclude
  exactly its judgment premises in order (`premises`, which also requires
  every projection a premise names to be defined), and its children are valid.

Equality of derivations is equality of `vtree`s: the same rule instance at
every node, with the same data, and the same children in the same order. That
is the document's derivation identity: two trees of rule instances are the
same tree exactly when they agree at every node. There are no proof
certificates in a `vtree`: the propositions the rule asks (`S(ρ)(i) = K`,
`(K τ⃗') ∈ Ctors(τ)`, `IsCursor`, the projections) are proved about a tree by
`Valid`, never stored in it, so no statement about derivations ever compares
proofs. The data the rule leaves existentially chosen (`K`, `τ⃗'`, and the
children, which fix every `g_j` and `f_k`) is tree data; data the rule's
equations fix (`n`, `m`, `p`, `d_j`, `f_0`) is stored too, and `InstOK`
checks the equations, so storing it adds nothing a valid tree could vary.

The store is the judgment's ambient parameter, not tree data: `Valid` reads a
tree at a store, and lem:vwf-fun (2) is the statement that the same tree is
valid at the extended store.

The correspondence with the rule as the document states it is proved in both
directions at the level of judgments: `VWF_iff_tree` says that a judgment is
derivable by the inductive rule iff some valid tree concludes it. This is
**derivability correspondence**, not a bijection between derivations: it does
not say that distinct derivations by the rule give distinct trees, or that
every tree arises from exactly one derivation. At the level of one node,
`Valid_inv` says that `Valid` at a node is exactly `InstOK`, the children's
conclusions, and the children's validity. That a valid `vtree` is a
derivation in the document's sense (def:derivation), with the same rule
instances and ordered premises, is a reading of the encoding (**S**): the
tree stores each instance's data and its children in premise order, and
`Valid` checks the rule at every node. No theorem identifies derivations of
the inductive `VWF` with trees, and none is needed: proofs of `VWF` are not
used as derivation objects.

The typing judgments use the same explicit-tree approach (rule-instance trees
`rtree TLabel` with `TValid`, and the inductive `Typing`, related by
`Typing_iff_tree`); the decision is recorded in [milestone 4](CORRESPONDENCE-HISTORY.md#milestone-4).

**Partial operations and freshness.**
- Partial functions are relations with separate functionality and domain
  theorems (`TypeOfField`, `TypeAt`), or `option`-valued functions with
  definedness theorems (`proj`, `root_at`).
- Every result that uses a partial value states its definedness explicitly
  (see lem:cursor-proj below), so a vacuous `None = None` cannot stand in for
  a document equation.
- Recursion through `▷` uses fuel where it is computed (`paths_fuel`,
  `zero_fuel`); the public operations use the fuel `length DD`, proved
  sufficient under `⊢data` (D1), so exhaustion never changes their value
  there (`zero_fuel_insufficient` shows that too little fuel would).
- Freshness is satisfiable through the `Infinite` instances
  (`exists_fresh_name`). A transition's freshness condition is checked against
  the finite footprint of the configuration and the enclosing expression
  (`FreshForTransition`, def:fresh-dynamic; supplies exist by
  `fresh_picks_exist`).

## Results

| label | Rocq | file | status |
|---|---|---|---|
| lem:cursor-proj | `lem_cursor_proj` (all three items); `lem_cursor_proj_compose` (item 1), `lem_cursor_proj_replace` (item 2), `lem_cursor_proj_tag_next` (item 3) | Results/Cursor | K, M |
| lem:vwf-fun | `lem_vwf_fun_functional` (derivation identity and end cursor), `lem_vwf_fun_extend` (extension, same tree); `lem_vwf_fun_functional_VWF`, `lem_vwf_fun_extend_VWF` (the same on the judgment `VWF`) | Results/Traversal | K, M |
| lem:aenv-domain-grows | `lem_aenv_domain_grows`, `aenv_domain_incl` (reading [38](CORRESPONDENCE-HISTORY.md#reading-38)) | Results/AllocDomain | K, M |
| lem:phi-monotone | `phi_monotone_out`, `phi_monotone_in`, `phi_monotone_in_nodes`, `lem_phi_monotone` (reading [38](CORRESPONDENCE-HISTORY.md#reading-38)) | Results/AllocDomain | K, M |
| lem:write-fixed | `lem_write_fixed` (source sharing), `write_fixed_writer`, `installed_own`, `local_update_off` (readings [39](CORRESPONDENCE-HISTORY.md#reading-39)–[40](CORRESPONDENCE-HISTORY.md#reading-40)) | Results/Effects | K, M |
| lem:silent-clause | `lem_silent_clause`, `silent_clause_one`, `trace_silent` (reading [42](CORRESPONDENCE-HISTORY.md#reading-42)) | Results/Effects | K, M |
| lem:trace-last-write | `lem_trace_last_write`, `lem_trace_last_write_core` (readings [41](CORRESPONDENCE-HISTORY.md#reading-41), [43](CORRESPONDENCE-HISTORY.md#reading-43)) | Results/Effects | K, M |
| lem:vwf-inv | `lem_vwf_inv` (source statement); `vwf_inv_data`, `thread`, `node_view` (supporting) (reading [92](CORRESPONDENCE-HISTORY.md#reading-92)) | Results/VWFMeta | K, M |
| lem:vwf-forward | `lem_vwf_forward`; `vwf_curle`, `Valid_curle` (shape-free) (readings [91](CORRESPONDENCE-HISTORY.md#reading-91), [93](CORRESPONDENCE-HISTORY.md#reading-93)) | Results/VWFMeta | K, M |
| lem:vwf-interval | `lem_vwf_interval`; `vwf_written` (reading [93](CORRESPONDENCE-HISTORY.md#reading-93)) | Results/VWFMeta | K, M |
| lem:vwf-decomp | `lem_vwf_decomp`, `lem_vwf_decomp_valid`; `vwf_decomp_tree`, `DecUse`, `occ`, `vwf_root_eq_proj` (reading [93](CORRESPONDENCE-HISTORY.md#reading-93)) | Results/VWFMeta | K, M |
| lem:creal-wellfounded | `lem_creal_wellfounded` (without `⊢data`; `MWF` explicit); items `creal_rank_defined`, `creal_rank_lt_on`, `creal_acyclic` and `creal_no_poschain_cycle`, `creal_chainroot_total`, `creal_chainroot_unique`; `rank_on`, `IsCursor_paths_finite`; wrappers `lem_creal_wellfounded_WfDecl`, `creal_rank_lt`, `path_rank`; `chainroot_at_entry` (readings [94](CORRESPONDENCE-HISTORY.md#reading-94), [144](CORRESPONDENCE-HISTORY.md#reading-144)) | Results/CrealWF | K, M |
| lem:inversion | `lem_inversion_rule`; `tinv_*` per form; `tinv_outputs_*` (reading [95](CORRESPONDENCE-HISTORY.md#reading-95)) | Results/Inversion | K, M |
| lem:descent | `lem_descent`, `descent_node`, `descent_focus`, `descent_transport` (reading [96](CORRESPONDENCE-HISTORY.md#reading-96)) | Results/Descent | K, M |
| lem:progress-core | `lem_progress_core`; `progress_gen` (whole-context freshness); base steps `step_*`; `field_chain_entry` (reading [98](CORRESPONDENCE-HISTORY.md#reading-98)) | Results/Progress | K, M (the dynamic rules as the author settled them: milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), readings [753](CORRESPONDENCE-HISTORY.md#reading-753)–[761](CORRESPONDENCE-HISTORY.md#reading-761)) |
| thm:progress | `thm_progress`, `thm_progress_loc` (reading [98](CORRESPONDENCE-HISTORY.md#reading-98)) | Results/Progress | K, M (the dynamic rules as the author settled them: milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), readings [753](CORRESPONDENCE-HISTORY.md#reading-753)–[761](CORRESPONDENCE-HISTORY.md#reading-761)) |
| lem:output-atoms | `lem_output_atoms`, `lem_output_atoms_pat`; `tree_atoms`, `support_atoms`, `rule_atoms`, `result_atoms` (reading [99](CORRESPONDENCE-HISTORY.md#reading-99)) | Results/OutputAtoms | K, M |
| lem:rename-atom | `lem_rename_atom` (source hypotheses), `lem_rename_atom_textual`; `TValid_am`, `tree_fresh`, `repl_inj_support`, `node_cenv_exact`; extension `rename_atom_pat` (readings [100](CORRESPONDENCE-HISTORY.md#reading-100)–[102](CORRESPONDENCE-HISTORY.md#reading-102)) | Results/RenameAtom | K, M |
| lem:subst-reg | `lem_subst_reg` (source hypotheses), `rename_reg_tree`; `TValid_rg`, `theta_ext_rel`, `theta_fresh_nodes`; extension `subst_reg_pat` (readings [105](CORRESPONDENCE-HISTORY.md#reading-105)–[106](CORRESPONDENCE-HISTORY.md#reading-106)) | Results/SubstReg | K, M |
| lem:mustagree-rename | `lem_mustagree_rename`, `lem_mustagree_rename_pat` (both items); item 1 `lem_mustagree_rename_atom` (reading [103](CORRESPONDENCE-HISTORY.md#reading-103)); item 2 `lem_mustagree_rename_region`, `MustAgree_rg`, `IsTrace_rg_1`/`_2` (reading [108](CORRESPONDENCE-HISTORY.md#reading-108)) | Results/MustAgreeRename, Results/TraceRegion | K, M |
| lem:rename-var | `lem_rename_var` (source hypotheses; `x' ∉ dom Γ` unused) (reading [110](CORRESPONDENCE-HISTORY.md#reading-110)) | Results/SubstVal | K, M |
| lem:subst-val | `lem_subst_val` (source hypotheses), `lem_subst_val_any`, `tsubst_CaSubst`, `typed_ArFree`, `tsubst_csub_alpha`; `dletval_typed` (readings [109](CORRESPONDENCE-HISTORY.md#reading-109)–[112](CORRESPONDENCE-HISTORY.md#reading-112)) | Results/SubstVal, Results/ValSubst | K, M; the operational bridges on `osub`: `dletval_bridge`, `dcase_bridge` (modulo `CaseAtomsFixed`), Results/SubstBridge (milestone [17.1](CORRESPONDENCE-HISTORY.md#milestone-17.1), readings [113](CORRESPONDENCE-HISTORY.md#reading-113)–[116](CORRESPONDENCE-HISTORY.md#reading-116)); `CaseAtomsFixed` derived and the bridge closed: `case_atoms_fixed`, `dcase_bridge_closed`, Results/CaseAtoms (milestone [18](CORRESPONDENCE-HISTORY.md#milestone-18), readings [123](CORRESPONDENCE-HISTORY.md#reading-123)–[124](CORRESPONDENCE-HISTORY.md#reading-124)) |
| lem:subst-fresh | `lem_subst_fresh` (source hypotheses; the two-environment generalization needs `dom Θ ⊆ dom Θc`), `lem_subst_fresh_same_theta` (the source's one environment), `lem_subst_fresh_nodes`, `lem_subst_fresh_keyed`; `subst_fresh_tree`, `fr_inv`, `TValid_vt`, `tree_regions`, `region_scope`; D-App interface `dapp_stage1_typed` (readings [125](CORRESPONDENCE-HISTORY.md#reading-125)–[133](CORRESPONDENCE-HISTORY.md#reading-133)) | Results/SubstFresh, Results/FreshenInv, Results/FreshenVar, Results/RegionSupport | K, M |
| lem:subst-loc | `lem_subst_loc` (the seven conditions), `lem_subst_loc_nodes`; `TValid_sl`, `Rule_X_sl`, `free_nodes`, `tree_regions_j`; the action `sl_*` and its laws; `σ_out` corollary `sigma_out_typed` (readings [134](CORRESPONDENCE-HISTORY.md#reading-134)–[143](CORRESPONDENCE-HISTORY.md#reading-143)) | Results/SubstLoc, Results/LocAction, Results/RegionSupportJ, LocAction | K, M |
| lem:sigma-split | `lem_sigma_split_all` (the three items); items ss:wf and ss:inj: `lem_sigma_split` (readings [151](CORRESPONDENCE-HISTORY.md#reading-151)–[159](CORRESPONDENCE-HISTORY.md#reading-159)); ss:carry: `lem_sigma_split_carry`, conditional as stated (reading [177](CORRESPONDENCE-HISTORY.md#reading-177)), through `relocate_exp`, `sigma_par_carry_call` (readings [161](CORRESPONDENCE-HISTORY.md#reading-161)–[169](CORRESPONDENCE-HISTORY.md#reading-169)) | Results/SigmaCarry, Results/CallCensus, Results/CallSplit, CallSplit, Results/Relocate, Relocate, Results/SigmaPar | K, M |
| lem:family-retired | `lem_family_retired` (input consumable-set hypothesis dropped), through `fam_closed` (reading [172](CORRESPONDENCE-HISTORY.md#reading-172)) | Results/PendingOut | K, M |
| lem:pinned | `lem_pinned` | Results/Nursery | K, M (reading [118](CORRESPONDENCE-HISTORY.md#reading-118)) |
| lem:nursery | `nursery_intro`, `nursery_intro_at`, `nursery_pattern`, `nursery_out`, `pending_prov`, `atom_prov` | Results/Nursery | K, M (reading [119](CORRESPONDENCE-HISTORY.md#reading-119)) |
| lem:disjoint | `lem_disjoint`, `lem_disjoint_src` | Results/Nursery | K, M (reading [121](CORRESPONDENCE-HISTORY.md#reading-121)) |
| lem:disjoint-descends | `disjoint_descends`, `lem_disjoint_descends`, `lem_disjoint_descends_pat` | Results/Nursery | K, M (reading [120](CORRESPONDENCE-HISTORY.md#reading-120)) |
| lem:result-loc | `result_dest`, `lem_result_loc` | Results/Nursery | K, M (reading [122](CORRESPONDENCE-HISTORY.md#reading-122)) |
| lem:uenv-flow-facts | item 1 `Gen_acyclic`, `Flow_antisym` (reading [35](CORRESPONDENCE-HISTORY.md#reading-35)); item 2 `sibling_incomparable`; item 3 `sandwich`; item 4 `branch_one_clause`; item 5 `comparable_iff_branch` (reading [37](CORRESPONDENCE-HISTORY.md#reading-37)) | Results/Flow | K, M |

### lem:cursor-proj, exact statements

All three take `DD : Decls` implicitly and **no** well-formedness hypothesis.
`TypeOfField`'s own uniqueness clause gives all the functionality they use.

**Item 1, composition.** `lem_cursor_proj_compose τ c π0 τ0 π1`:

    IsCursor DD τ c → PathOf DD τ π0 → TypeAt DD τ π0 τ0 → PathOf DD τ0 π1 →
    PathOf DD τ (π0 ++ π1) ∧
    (∀ τ1, TypeAt DD τ (π0 ++ π1) τ1 ↔ TypeAt DD τ0 π1 τ1) ∧
    ∃ c0, proj c π0 = Some c0 ∧ IsCursor DD τ0 c0 ∧
    ∃ c1 τ1, proj c0 π1 = Some c1 ∧ proj c (π0 ++ π1) = Some c1 ∧
      TypeAt DD τ (π0 ++ π1) τ1 ∧ TypeAt DD τ0 π1 τ1 ∧ IsCursor DD τ1 c1 ∧
      root_at c (π0 ++ π1) = Some (cur_idx c1) ∧ root_at c0 π1 = Some (cur_idx c1)

The hypotheses are the document's:
- `c : LayoutCursor(τ)` is `IsCursor DD τ c`;
- `π0 ∈ paths(τ)` is `PathOf DD τ π0`;
- `π1 ∈ paths(typeAt(τ, π0))` is `TypeAt DD τ π0 τ0` with `PathOf DD τ0 π1`.

`PathOf DD τ π0` follows from `TypeAt DD τ π0 τ0` (`TypeAt_PathOf`). It is
kept because the document states it.

The four conclusions are the document's four, with their definedness made
explicit:
- `π0.π1 ∈ paths(τ)`.
- The type equation, as equality of partial values (`↔` at every `τ1`), plus
  existence of the common value.
- The projection equation, with both sides defined and equal to one cursor
  `c1` of the common type.
- The index equation, read at `c1`'s root.

`IsCursor DD τ0 c0` and `IsCursor DD τ1 c1` are the cursor sorts. The proof
says that "the type equation is what makes the two sides cursors of one
type".

**Item 2, replacement.** `lem_cursor_proj_replace τ c κ τj g`:

    IsCursor DD τ c → InFac DD τ κ → TypeOfField DD (kcon κ) (kidx κ) τj →
    IsCursor DD τj g →
    IsCursor DD τ (replace c κ g) ∧
    root_at (replace c κ g) [] = root_at c [] ∧
    (∀ κ' π, PathOf DD τ (κ' :: π) → κ' ≠ κ →
      is_Some (proj c (κ' :: π)) ∧ proj (replace c κ g) (κ' :: π) = proj c (κ' :: π)) ∧
    (∀ π1, PathOf DD τj π1 →
      is_Some (proj g π1) ∧ proj (replace c κ g) (κ :: π1) = proj g π1)

The hypotheses are the document's: `κ = (K,j) ∈ Fac(τ)`, and
`g : LayoutCursor(TypeOfField(K,j))` is `TypeOfField … τj` with
`IsCursor DD τj g`. The conclusions are:
- `c*` is again a cursor of `τ`;
- `c*(ε) = c(ε)` as root indices, never as whole cursors;
- the two projection equations, each with its definedness.

**Item 3, tag advance.** `lem_cursor_proj_tag_next τ c`:

    IsCursor DD τ c →
    IsCursor DD τ (tag_next c) ∧
    (∃ i, root_at c [] = Some i ∧ root_at (tag_next c) [] = Some (i + 1)) ∧
    (∀ κ π, PathOf DD τ (κ :: π) →
      is_Some (proj c (κ :: π)) ∧ proj (tag_next c) (κ :: π) = proj c (κ :: π))

`tagNext(c)(ε) = c(ε) + 1` holds as root indices. Projections at non-empty
paths are unchanged and defined.

**The empty path.** As the lemma's closing sentence says, items 2 and 3 speak
of the root index at `ε`: `c↓ε` is the whole cursor, which both operations
change. No conclusion equates whole cursors. `tag_next_neq` (**K**) proves
`tag_next c ≠ c` for every cursor. The example `replace_box` exhibits a
replacement that changes the cursor.

### D1–D3: well-founded factoring, paths, and the zero cursor

**Orientation.** `Packs DD parent child` is `parent ▷ child`: `child` is the
field type at a factored position of `parent`. The document's recursions go
from `parent` to `child`, so the relation that must be well founded is
`PacksChild DD child parent := Packs DD parent child`.

**D3, well-foundedness.** `Packs_wf`:

    (∀ τ, ¬ tc (Packs DD) τ τ) → well_founded (PacksChild DD)

The only hypothesis is item 4 of `⊢data`; finiteness comes from `dd⃗` being a
list. No rank on types is assumed: along a `▷`-chain the types are distinct
(acyclicity) and are declared names, so a chain has at most `length DD`
steps, and `Acc` is proved by induction on the remaining budget.
`WfDecl_Packs_wf : WfDecl DD → well_founded (PacksChild DD)`.

**D3, adequacy of the inductive predicates.** Three different facts, kept
apart:
- *Recursion on the finite path* (`typeAt`, `paths`): no hypothesis on `dd⃗`.
  `PathOf_unfold` and `TypeAt_unfold` show that the inductives satisfy the
  defining equations (`PathsStep`, `TypeAtStep`, the document's clauses with
  their side conditions); `PathOf_unique_solution` and
  `TypeAt_unique_solution` show that any predicate satisfying them is
  pointwise equivalent to the inductive, by induction on the path.
  `type_at` computes `typeAt` by structural recursion on the path:
  `type_at_complete : TypeAt DD τ π τ' → type_at DD τ π = Some τ'`, and
  `type_at_spec : NamesUnique DD → (type_at DD τ π = Some τ' ↔ TypeAt DD τ π τ')`.
- *Recursion through factoring* (`LayoutCursor`, `zeroCursor`):
  `IsCursor_unfold` and `IsZeroCursor_unfold` (no hypothesis) give the
  equations `CursorStep` and `ZeroStep`; `IsCursor_unique_solution` and
  `IsZeroCursor_unique_solution` (hypothesis: `well_founded (PacksChild DD)`)
  show that any predicate satisfying them agrees with the inductive at every
  type and **every cursor**, by well-founded induction on the type. The
  recursive interpretation itself is `LayoutCursorRec hwf`, defined by
  well-founded recursion (`Fix`) along `PacksChild` exactly as the document
  defines `LayoutCursor(τ)`; `LayoutCursorRec_iff hwf τ c :
  LayoutCursorRec hwf τ c ↔ IsCursor DD τ c` holds for any proof `hwf`.
- *Pointwise equivalence, not equality of predicate functions.* Every
  adequacy statement above is `∀ τ c, … ↔ …`. None states equality of two
  functions into `Prop`, which would need functional and propositional
  extensionality. `LayoutCursorRec_iff` unfolds `Fix` with `Fix_F_eq`, which
  holds by computation, and inducts on the accessibility proof, so it needs no
  extensionality either.

**D1, paths.** `PathOf_length_bound`:

    (∀ τ, ¬ tc (Packs DD) τ τ) → PathOf DD τ π → length π ≤ length DD

`paths_fuel_spec : NamesUnique DD → (π ∈ paths_fuel DD f τ ↔ PathOf DD τ π ∧
length π ≤ f)`, and so `paths_of_spec : WfDecl DD → (π ∈ paths_of DD τ ↔
PathOf DD τ π)`: an exact enumeration, and `paths_finite` (`∃ l, ∀ π, π ∈ l ↔
PathOf DD τ π`). Name uniqueness is needed for the enumeration because a path
step needs `TypeOfField` to be defined.

**D2, the zero cursor.** `zero_fuel_spec : NamesUnique DD → (∀ π, PathOf DD τ
π → length π ≤ f) → IsZeroCursor DD τ (zero_fuel DD f τ)`, hence:
- `zero_cursor_spec : WfDecl DD → IsZeroCursor DD τ (zero_cursor DD τ)` at
  every type (at an undeclared type `Fac(τ)` is empty and the cursor is
  `⟨0⟩`); `zero_cursor_exists`;
- `IsZeroCursor_eq_zero_cursor : WfDecl DD → (IsZeroCursor DD τ c ↔ c =
  zero_cursor DD τ)`, with milestone 1's `IsZeroCursor_unique`;
- `zero_cursor_eqn : WfDecl DD → cur_idx (zero_cursor DD τ) = 0 ∧ ∀ κ c,
  cur_sub (zero_cursor DD τ) !! κ = Some c ↔ ∃ τj, InFac DD τ κ ∧
  TypeOfField DD (kcon κ) (kidx κ) τj ∧ c = zero_cursor DD τj`, def:zerocursor's
  equation;
- `zero_cursor_unique_solution : WfDecl DD → (z satisfies that equation at
  every type) → ∀ τ, z τ = zero_cursor DD τ`.

### Milestone [3](CORRESPONDENCE-HISTORY.md#milestone-3): exact statements

`DD : Decls` and `Θ : Theta` are implicit unless written.

**Evaluation contexts.**
- `fill_comp E1 E2 e : fill (ctx_comp E1 E2) e = fill E1 (fill E2 e)`.
- `decomposition_unique E e0 e : e = fill E e0 → is_let e0 = false → E =
  max_ctx e ∧ e0 = focus e`.
- `decomposition_prefix E e0 : max_ctx (fill E e0) = ctx_comp E (max_ctx e0)
  ∧ focus (fill E e0) = focus e0`.

**Function lookup.**
- `FunctionLookup_functional` (no hypothesis).
- `function_lookup_spec FD f ts xs e : FunNamesUnique FD → (function_lookup
  FD f = Some (ts, xs, e) ↔ FunctionLookup FD f ts xs e)`.

**Θ extension.**
- `ThetaExt_refl`, `ThetaExt_trans`, `ThetaExt_dom`.
- `ThetaExt_insert_fresh Θ R τ : Θ !! R = None → ThetaExt Θ (<[R := τ]> Θ)`.

**Observation.**
- `Observe_functional A R π o1 o2 : Observe DD Θ A R π o1 → Observe DD Θ A
  R π o2 → o1 = o2`.
- `Observe_total A R π : AOfSort DD Θ A → APositions DD Θ A (MkPos R π) → ∃
  o, Observe DD Θ A R π o`.
- `observe_spec A R π o : observe DD Θ A R π = Some o ↔ Observe DD Θ A R π
  o` (no hypothesis; [M3](CORRESPONDENCE-HISTORY.md#milestone-3) needed `NamesUnique DD`).
- `Observe_proper A1 A2 R π o : AEnvEq A1 A2 → Observe DD Θ A1 R π o ↔
  Observe DD Θ A2 R π o`.
- `ObsAgree_undefined_l A1 A2 R π : (∀ o, ¬ Observe DD Θ A1 R π o) → ¬
  ObsAgree DD Θ A1 A2 R π`.

**Operations** (stated in [M3.2](CORRESPONDENCE-HISTORY.md#milestone-3) on production environments; no result
assumes `⊢data` or name uniqueness).
- `a_point_unstarted A R π L : A !! R = Some Unstarted → a_point DD Θ A R π
  L = None`, and the same for a missing entry and for `a_desc`.
- `a_desc_Some A R π L A' : a_desc DD Θ A R π L = Some A' ↔ ∃ τR f, Θ !! R
  = Some τR ∧ PathOf DD τR π ∧ A !! R = Some (Started f) ∧ A' = <[R :=
  Started (fam_desc DD τR π L f)]> A`. [M3](CORRESPONDENCE-HISTORY.md#milestone-3)'s `a_desc_spec` needed
  `WfDecl DD`.
- `a_desc_observe_out A R π L A' π' o : a_desc DD Θ A R π L = Some A' → ¬
  Desc DD τ_R π π' → (Observe DD Θ A' R π' o ↔ Observe DD Θ A R π' o)`.
- `AOfSort_desc : AOfSort DD Θ A → a_desc DD Θ A R π L = Some A' → AOfSort
  DD Θ A'`. [M3](CORRESPONDENCE-HISTORY.md#milestone-3)'s version needed `NamesUnique DD`. Every operation preserves
  `AShape`/`AOfSort` with no hypothesis.
- `a_point_proper A1 A2 R π L : AEnvEq A1 A2 → opt_rel AEnvEq (a_point DD Θ
  A1 R π L) (a_point DD Θ A2 R π L)`, and likewise for every operation.

**Finite refinement.**
- `fin_point_ref A R π L : opt_rel AEnvEq (aenv_of_fin <$> fin_point DD Θ A
  R π L) (a_point DD Θ (aenv_of_fin A) R π L)`.
- `fin_desc_ref A R π L : WfDecl DD → opt_rel AEnvEq (aenv_of_fin <$>
  fin_desc DD Θ A R π L) (a_desc DD Θ (aenv_of_fin A) R π L)`.
- `aenv_representable_iff A : (∃ A', AEnvEq (aenv_of_fin A') A) ↔ ∀ R f, A
  !! R = Some (Started f) → ∃ l, ∀ π, is_Some (f π) → π ∈ l`.

**Resolution.**
- `MRes_exact M l c : MKeysTyped DD Θ M → M !! l = Some c → MRes DD Θ M l c`.
- `MRes_functional M l c1 c2 : MAtomsUnique M → MRes DD Θ M l c1 → MRes DD Θ
  M l c2 → c1 = c2`.
- `MRes_typed M l c : MKeysTyped DD Θ M → MRes DD Θ M l c → ∃ τR τ, Θ !!
  pos_region (loc_pos l) = Some τR ∧ TypeAt DD τR (pos_path (loc_pos l)) τ ∧
  IsCursor DD τ c`.
- `MRes_proj M L R π c τR τ π2 : MKeysTyped DD Θ M → MRes DD Θ M (L^{R.π}) c
  → Θ !! R = Some τR → TypeAt DD τR π τ → PathOf DD τ π2 → ∃ c2, proj c π2 =
  Some c2 ∧ MRes DD Θ M (L^{R.(π ++ π2)}) c2`.
- `alloc_positions_spec M ρ : WfDecl DD → MKeysTyped DD Θ M → (ρ ∈
  alloc_positions DD Θ M ↔ AllocPos DD Θ M ρ)`; `AllocPos_finite`.
- `MWF_extend M L R π c τR τ : MWF DD Θ M → (∀ l c', M !! l = Some c' →
  loc_atom l ≠ L) → Θ !! R = Some τR → TypeAt DD τR π τ → IsCursor DD τ c →
  MWF DD Θ (<[L^{R.π} := c]> M)`.
- `MRes_extend` (the same freshness premise) keeps every resolution.

**Store view.**
- `max_idx_upper`, `max_idx_attained` and `max_idx_empty_iff : written_at S
  ρ = ∅ ↔ max_idx S ρ = -1` together are the defining equation.
- `max_idx_snoc_same S ρ i K : max_idx (snoc S (ρ[i]) K) ρ = Z.max (max_idx S
  ρ) i`; `max_idx_snoc_other`.
- `allocated_unwritten M S ρ : AllocPos DD Θ M ρ → (∀ i, ρ[i] ∉ addrs S) →
  store_dom DD Θ M S ρ ∧ written_at S ρ = ∅ ∧ max_idx S ρ = -1`.
- `RuntimeStoreWF_snoc`, `RuntimeStoreWF_extend`,
  `RuntimeStoreWF_Stamp_unique`.

**Names.**
- `fresh_atom_exists occs : Fresh (NAtom (fresh (list_to_set (atoms_of
  occs)))) occs`, and likewise for regions and variables.
- `expr_binders_names`, `expr_fv_names`, `expr_calls_names`: binders, free
  variables and calls are occurrences.
- `AEnvOcc_fin A a : AEnvOcc (aenv_of_fin A) a ↔ a ∈ aenv_names A`.
- `AEnvOcc_proper A1 A2 a : AEnvEq A1 A2 → AEnvOcc A1 a ↔ AEnvOcc A2 a`.
- `fresh_atom_exists_aenv A : AtomsFinite A → ∃ L, AFresh (NAtom L) A`.
- `a_desc_occ_elim A R π L A' a : a_desc DD Θ A R π L = Some A' → AEnvOcc A'
  a → a = NAtom L ∨ AEnvOcc A a`.

**Node occurrences.**
- `subtree_at_app t p q : subtree_at t (p ++ q) = subtree_at t p ≫= λ s,
  subtree_at s q`.
- `subtree_at_sub`, `subtree_at_child`, `subtree_at_tmap`,
  `label_at_tmap_preserves`.
- `elem_of_subtrees_addr t t' : t' ∈ subtrees t ↔ ∃ p, vt_at t p = Some t'`.
- `rtree_rel_subtree Rl t u p s : rtree_rel Rl t u → subtree_at t p = Some s
  → ∃ v, subtree_at u p = Some v ∧ rtree_rel Rl s v`.

### lem:vwf-fun, exact statements

**Part 1.** `lem_vwf_fun_functional St ρ c τ c1 c2 t1 t2`:

    WfDecl DD → WriteOnce St →
    Valid DD St t1 → vconcl t1 = VJ ρ c τ c1 →
    Valid DD St t2 → vconcl t2 = VJ ρ c τ c2 →
    c1 = c2 ∧ t1 = t2

The hypotheses are the lemma's: `⊢data`, and condition 2 of the write log at
`S`. The conclusion is the lemma's two: the end cursor is unique, and a
derivable instance has exactly one derivation, as equality of derivation
trees (above), not of read sets or end cursors. It rests on `vtree_unique`
(two valid trees with the same position, input cursor and datatype are equal),
proved by induction on the tree with the node step `inst_unique`, which uses
only item 1 of `⊢data` and the functionality of `S(ρ)(i)`. No clause of
store well-formedness, no allocation environment and no configuration
condition is assumed. `lem_vwf_fun_functional_VWF` is the end-cursor part on the
judgment `VWF`.

**Part 2.** `lem_vwf_fun_extend St St' ρ c τ c' t`:

    WfDecl DD → Extends St St' → WriteOnce St' →
    Valid DD St t → vconcl t = VJ ρ c τ c' →
    Valid DD St' t ∧ vconcl t = VJ ρ c τ c'

The ambient store changes from `St` to `St'`; the tree `t` (every rule
instance, every child, the end cursor `c'`, the read set) is identical.
`⊢data` is the lemma's standing hypothesis; the proof does not use it.
`lem_vwf_fun_extend_VWF` is the same on the judgment `VWF`.

### def:readset

`reads : vtree → gset Addr` is the root's tag-read cell `ρ[i]` together with
the union of the children's read sets (`reads_node` splits the union into
the `m` factored and the `p` self-recursive children). It is a function of the
tree alone, so it is preserved by extension (`reads_extend`) and determined by
the judgment where part 1 applies (`reads_of_judgment`). `elem_of_reads`: an
address is in the read set iff it is the tag-read cell of some node, so a
cursor entry that a node only carries contributes nothing
(`ex_leaf_carried_entry_not_read`). `reads_sound`: in a valid tree, every
address of the read set is read from the store, with the tag the node read
(`TagAt`); `reads_in_addrs`: it is in `addrs S`.

### Supporting facts (not numbered results of the document)

Each is **K**. The statement is read against the definition it supports
(**M**).

| supports | Rocq | statement (hypotheses → conclusion) |
|---|---|---|
| def:ctors-typeoffield | `InCtors_unique` | `NamesUnique DD`, `InCtors DD τ1 K τs1`, `InCtors DD τ2 K τs2` → `τ1 = τ2 ∧ τs1 = τs2` |
| | `TypeOfField_functional` | `TypeOfField DD K j τ1`, `TypeOfField DD K j τ2` → `τ1 = τ2` |
| | `TypeOfField_exists` | `NamesUnique DD`, `InCtors DD τ K τs`, `1 ≤ j`, `j ≤ length τs` → `∃ τ', TypeOfField DD K j τ' ∧ τs !! (j-1) = Some τ'` |
| | `TypeOfField_of_InCtors`, `TypeOfField_inv` | field lookup read off, and back to, a declaring entry |
| | `TypeOfField_index_invalid` | `InCtors DD τ K τs`, `j = 0 ∨ length τs < j` → `¬ TypeOfField DD K j τ'` |
| | `TypeOfField_undeclared` | an undeclared constructor has no field types |
| def:wfdecl | `TypeOfField_declared` | `WfDecl DD`, `TypeOfField DD K j τ'` → `Declared DD τ'` (the consequence item 2 states) |
| | `Ctors_nonempty` | `WfDecl DD`, `Declared DD τ` → `∃ K τs, InCtors DD τ K τs` (item 5) |
| | `Packs_acyclic_of_rank` | a rank decreased by every `▷`-edge → item 4 |
| def:factored | `field_factored_or_self`, `InFac_InSelf_disjoint`, `InFac_TypeOfField`, `InFac_Packs`, `InFac_index_valid` | every declared field is factored or self-recursive, not both (item 1); a factored position has a field type, which is a `▷`-successor, at a valid one-based index |
| def:typeat | `TypeAt_functional` | `TypeAt DD τ π τ1`, `TypeAt DD τ π τ2` → `τ1 = τ2` |
| | `TypeAt_PathOf`, `PathOf_TypeAt`, `PathOf_iff_TypeAt` | `PathOf DD τ π ↔ ∃ τ', TypeAt DD τ π τ'`: `typeAt` is defined exactly at `paths(τ)` |
| | `TypeAt_app`, `TypeAt_app_inv`, `PathOf_app`, `PathOf_app_inv` | composition and splitting along `π0 ++ π1` |
| def:cursor-ops | `proj_app`, `root_at_app` | `proj c (π0 ++ π1) = proj c π0 ≫= λ c0, proj c0 π1`, and the same for `root_at` |
| | `IsCursor_proj` | `IsCursor DD τ c`, `TypeAt DD τ π τ'` → `∃ c', proj c π = Some c' ∧ IsCursor DD τ' c'` (projection preserves the cursor sort) |
| | `proj_defined_iff` | `IsCursor DD τ c` → `(is_Some (proj c π) ↔ PathOf DD τ π)` |
| | `replace_IsCursor` | `IsCursor DD τ c`, `InFac DD τ κ`, `TypeOfField … τj`, `IsCursor DD τj g` → `IsCursor DD τ (replace c κ g)` |
| | `tag_next_IsCursor` | `IsCursor DD τ c` → `IsCursor DD τ (tag_next c)` |
| gr:concrete-locations | `cursor_eq_iff`, `IsCursor_ext` | equality of cursors (above) |
| def:zerocursor | `IsZeroCursor_iff` | `IsZeroCursor DD τ c ↔ IsCursor DD τ c ∧ ∀ π, PathOf DD τ π → root_at c π = Some 0` |
| | `IsZeroCursor_unique` | two zero cursors of one type are equal |
| def:factored | `elem_of_fac_keys`, `InFac_iff_fac_keys`, `fac_keys_spec` | `fac_keys DD τ` lists the factored positions with their field types (exactly, under `NamesUnique DD`) |
| def:ctors-typeoffield | `type_of_field_complete`, `type_of_field_spec` | the computed field type agrees with `TypeOfField` where defined, and exactly under `NamesUnique DD` |
| gr:writelog | `WriteOnce_snoc`, `WriteOnce_app_l`, `elem_of_addrs_snoc`, `addrs_set_spec` | condition 2 at `S · w`; prefixes; `addrs` at `S · w`; the derived set |
| def:storeview | `Lookup_functional`, `TagAt_functional` | `WriteOnce S`, two lookups at one address → the same tag |
| | `Lookup_addrs`, `addrs_Lookup`, `Stamp_iff_addrs`, `Stamp_lt`, `Stamp_unique`, `Stamp_snoc_last` | lookups and stamps exist exactly at written addresses; stamps are unique under condition 2; the last event's stamp |
| | `store_map_spec`, `store_map_Lookup` | `WriteOnce S` → the map view holds exactly the store's events |
| extension | `Extends_refl`, `Extends_snoc`, `Extends_trans`, `Extends_WriteOnce`, `Extends_Lookup`, `Extends_Stamp`, `Extends_TagAt`, `Extends_Lookup_old`, `Extends_addrs` | old reads and stamps are kept; condition 2 passes to the prefix; at an old address `S'` answers only what `S` answers |
| rule:vwfdata | `Valid_inv`, `Valid_sorts`, `Valid_subtrees` | `Valid` at a node unfolds to the rule; both cursors of every valid judgment are cursors of its type; subderivations are valid |
| | `VWF_of_tree`, `tree_of_VWF`, `VWF_iff_tree` | the two encodings of the rule derive the same judgments |

## Examples

`SoCal/Examples/Foundations.v` (**K**) is not a program example. No typing,
reduction or admission is involved. Its declarations are the document's
running example, `data P = MkP` and `data Tree = Leaf | Node P Tree Tree`,
with two more datatypes:
- `data Box = MkBox Tree P` factors to `Tree` and through it reaches `P` at
  depth two;
- `data Nat = Zero | Succ Nat` is purely self-recursive.

It proves:

- `DD_wf`: all five items of `⊢data` hold;
- one declaration list failing each item:
  - `DD_dup_con_not_wf`: a constructor name in two declarations;
  - `DD_incomplete_not_wf`: an undeclared field type;
  - `DD_interleaved_not_wf`: the document's rejected `Node Tree P Tree`;
  - `DD_cycle_not_wf`: `A ▷ B ▷ A`;
  - `DD_empty_not_wf`: a declaration with no constructor;
- the document's computed values:
  - `tof_Node_1`: `TypeOfField(Node, 1) = P`;
  - `Fac_Tree`: `Fac(Tree) = {(Node,1)}`;
  - `paths_Tree`: `paths(Tree) = {ε, (Node,1)}`;
  - `typeAt_tree_p`: `typeAt(Tree, (Node,1)) = P`;
  - `zero_P`, `zero_Tree`: `zeroCursor(P) = ⟨0⟩` and
    `zeroCursor(Tree) = ⟨0⟩ (Node, 1, ⟨0⟩)`;
- factored versus self-recursive fields:
  - `Fac_Box`, `Fac_P`: `Fac(Box) = {(MkBox,1), (MkBox,2)}` and `Fac(P) = ∅`;
  - `Fac_Nat`, `Self_Succ_1`, `paths_Nat`: `Fac(Nat) = ∅` while `Succ`'s field
    is self-recursive, so `paths(Nat) = {ε}`;
  - `Self_Node_2`, `path_Node_2_invalid`: `Node`'s second field is
    self-recursive and starts no path;
- invalid field indices: `tof_Node_0_invalid`, `tof_Node_4_invalid` and
  `Fac_Tree_invalid` reject indices `0` and `4` of the three-field `Node`;
- cursor formation:
  - `cP_IsCursor`, `cTree_IsCursor`, `cBox_IsCursor` build cursors;
  - `not_IsCursor_missing` rejects a missing entry, and
    `not_IsCursor_self_key` rejects an entry at a self-recursive key;
- the cursor operations:
  - `proj_box_p`: a non-empty projection along `(MkBox,1).(Node,1)`, with its
    root index;
  - `proj_box_compose`: the same, through `lem_cursor_proj_compose`;
  - `replace_box`, through `lem_cursor_proj_replace`;
  - `tag_next_box`, through `lem_cursor_proj_tag_next`;
  - `not_zero_Tree`: a cursor with a non-zero entry is not the zero cursor.

`SoCal/Examples/Layout.v` (**K**) evaluates the computed constructions:
- `paths_of_Box`, `paths_of_Tree_Nat`, `paths_of_Box_spec`, `type_at_Box`;
- `zero_cursor_values`: the computed zero cursors of `P`, `Tree`, `Box`, `Nat`
  are the document's;
- `zero_fuel_insufficient`: one step of fuel is not enough for `Box`, and its
  result is not a zero cursor;
- `no_zero_cursor_cyclic`: with `A ▷ B ▷ A`, neither type has a zero cursor,
  so D2 needs acyclicity.

`SoCal/Examples/Traversal.v` (**K**) builds actual traversal derivations and
checks their end cursors and read sets. The builders `leaf`, `mkp`, `node`,
`zero_t`, `succ_t` are proved valid at every store with the right tag reads:
- `ex_leaf`: a nullary constructor (`Leaf`), end cursor `⟨1⟩ (Node,1, ⟨0⟩)`,
  read set `{ρ0[0]}`; `ex_leaf_carried_entry_not_read`: the carried payload
  entry is not read;
- `ex_nat`: a self-recursive value, `Succ (Succ Zero)`, end `⟨3⟩`, reads
  `{ρ0[0], ρ0[1], ρ0[2]}`;
- `ex_node`: `Node(MkP, Leaf, Leaf)`, one factored field and two
  self-recursive children, with the store in the document's write order; end
  `⟨3⟩ (Node,1, ⟨1⟩)`, reads `{ρ0[0], ρ0.(Node,1)[0], ρ0[1], ρ0[2]}`;
  `ex_node_instance` reads the root instance off the tree (`n, m, p = 3, 1,
  2`, the cursor sequences, the children's positions); `ex_node_unique`: it is
  the only derivation of its judgment;
- `ex_box`: `MkBox(Node(MkP, Leaf, Leaf), MkP)`, a factored field whose value
  has a factored field, end `⟨1⟩ (MkBox,1, ⟨3⟩ (Node,1, ⟨1⟩)) (MkBox,2, ⟨1⟩)`,
  six reads;
- `ex_extend`: the tree of `ex_node`, unchanged, at the store extended by an
  event at a fresh address.

Rejections:
- `ex_dup_rejected`: a store that writes one address twice, with the same
  tag: not write-once, not a write log at any `W`, no tag read there, no valid
  traversal; its map view equals that of the one-event store;
- `ex_missing_read_rejected`: without the second `Leaf` tag, no derivation
  starts from `Node`'s root (proved with lem:vwf-fun (1) and (2): such a
  derivation would be the unique one at the completed store, which reads the
  missing cell);
- `ex_bad_cursor_rejected`: a cursor missing its `(Node,1)` entry starts no
  traversal, even of a `Leaf`;
- `ex_bad_thread_rejected`, `ex_bad_field_pos_rejected`,
  `ex_bad_count_rejected`, `ex_bad_replace_rejected`: wrong threading of the
  self-recursive cursors, a factored field traversed at the parent position, a
  missing child, and a replacement not written back are each not valid.

These examples exercise the traversal judgment only; they say nothing about
typing, reduction, program safety or termination in general.

`SoCal/Examples/Syntax.v` (**K**) is syntax only: the program is not typed,
admitted or run. It contains:
- `f_body`: a function body using every expression form, all four location
  expressions and a runtime location value, with a region local to the
  function body and one local to a `case` branch;
- `ex_scheme_roots`: two quantified atoms share a region, each at its root;
- `ex_function_lookup`: `Function(f)` returns scheme, parameters and body
  together; `ex_function_lookup_none`;
- `ex_focus`: the focus and the maximal context of a `let` chain;
- names:
  - `ex_binders` (the ordered binder list) and `ex_repeated_binder`;
  - `ex_fv_calls`: `f` is a call, not a free variable, but an occurrence;
  - `ex_not_fresh_binders`: a name occurring only as a clause binder, a
    `letregion` binder, or in an annotation is not fresh;
  - `ex_annotation_only`;
  - `ex_env_names`: names only in a map value or a key;
  - `ex_fresh_program`.

`SoCal/Examples/Envs.v` (**K**), on production environments:
- `ex_states`: unstarted, partial-started (a finite family read through
  `fam_of_fin`), total-started (`fam_const`) and missing states, observed;
- `ex_undefined_paths`: undefined outside the paths of the region's type;
- `ex_partial_not_of_sort`, `ex_shape`;
- `ex_agreement`: agreement at a `φ` position; none where an observation is
  undefined;
- `ex_distinct_states`: an empty started family, `φ` and a missing entry are
  pairwise inequivalent, though the first and last observe nothing;
- `ex_insert`;
- `ex_updates_unstarted`: point and descendant updates undefined at `φ` and
  at a missing entry;
- `ex_point`: point update, with the other path unchanged;
- `ex_desc`: descendant update at `(MkBox,1)`, covering itself and
  `(MkBox,1).(Node,1)`, with `ε` and `(MkBox,2)` unchanged;
- `ex_M0_wf`, `ex_resolve`: exact resolution and descendant resolution by
  projection; `ex_resolve_other_atom`;
- `ex_repeated_atom`: one atom at two keys rejected;
- `ex_alloc_positions`;
- `ex_store_view`: an allocated but unwritten position in `dom S` with
  `MaxIdx = -1`, a written one with `MaxIdx = 0`, `Cells`, and runtime store
  formation; `ex_max_idx_snoc`.

`SoCal/Examples/FinEnvs.v` (**K**), the refinement and infinite families.
These are operation examples, not typing derivations; claim 3 stays
source-reviewed.
- `ex_empty_partial`, `ex_const_bridge`, `ex_desc_bridge`: finite and
  partial families through the bridge;
- `ex_fin_env`: the finite environment `FA0`, with all four states,
  denotes `A0`; `ex_fin_observe`, `ex_undefined_ref`: the finite observation
  answers and is undefined as the production one; `ex_fin_ops`: finite point
  and descendant updates refine the production ones on `A0`;
- `ex_fin_fresh`: occurrence and freshness on a finite environment;
- `DD_cycle_names_unique`, `TA_unbounded`, `ex_cycle_not_finite` (claim 1);
- `ex_cycle_operations` (claim 2): from a finite environment, `a_desc` and
  `a_start` at `R0.ε` of type `A` yield environments observed at paths of
  length five and six and not finitely representable;
- `ex_const_freshness`: the infinite constant family has one occurring
  atom; `Lb` is fresh, `La` is not, and a fresh atom exists;
- `ex_no_fresh_atom`: one region, a family holding every atom, `AShape`
  holds, and no atom is fresh.

`SoCal/Examples/Deriv.v` (**K**), a generic tree experiment:
- `ex_twin_occurrences`: two equal children at addresses `[0]` and `[1]`;
- `ex_twin_compose`;
- `ex_twin_tmap`;
- `ex_node_addresses`: the traversal of `Node(MkP, Leaf, Leaf)` by address;
- `ex_case_layout`, `ex_case_clause_complete`: the T-Case layout on generic
  labels;
- `ex_rel_twin`, `ex_rel_address`: structural equivalence up to a data
  relation keeps the two equal children as two occurrences, relates them
  address by address to unequal children, and rejects a one-child tree.

`SoCal/Examples/Typing.v`, `TypingMore.v`, `TypingReject.v`,
`TypingCycle.v` (**K**; `TypingLib.v` holds their helpers). These are typing
derivations by the encoded rules, as valid trees:
- `ex_program_node` (T-Program, T-Let, T-DataConstructor, T-Var,
  T-LetLoc-Advance-Field, T-LetLoc-Advance-Tags, T-LetLoc-After): building
  `Node(MkP, Leaf, Leaf)` in the bootstrap region of type `Tree`, and
  `ex_program_node_typing` through the correspondence;
- `ex_function_program` (T-FunctionDef, T-App, T-Program): a function and a
  program calling it; the function judgment is child 0 of the program, with
  its body as its own child;
- `ex_equal_children`: a call with two equal argument subderivations at
  `[0]` and `[1]`, two nodes;
- `ex_case_two` (T-Case, T-Pattern): two clauses after the scrutinee,
  clause-complete; `ex_case_zero`: a case with no clause at a type with no
  constructor, valid at an arbitrary output, not clause-complete;
- `ex_concrete_loc` (T-Concrete-Loc);
- `ex_local_region` (T-LetRegion, T-LetLoc-Start): the body read at
  `Θ[R5 ↦ P]`, the node at `Θ` without `R5`;
- `ex_representatives`: the same derivation with the constant family and
  with the literal descendant override as representatives, both valid and
  equivalent;
- `ex_value_expr_premise`: a value judgment as T-Let's first premise is an
  expression premise;
- rejections: wrong child order (`ex_reject_child_order`) and count
  (`ex_reject_child_count`); a binder at the wrong position
  (`ex_reject_binder_position`); a variable at the wrong type
  (`ex_reject_var_type`); a destination at the wrong type
  (`ex_reject_destination_type`); swapped self-recursive chain locations
  (`ex_reject_threading`); `start` at a started region
  (`ex_reject_start_started`); `letregion` at a bound region
  (`ex_reject_letregion_bound`); a call whose result is not pending
  (`ex_reject_call_not_pending`);
- chain roots: none on a cycle of `advanceField` links
  (`ex_chainroot_cycle`); a root at a non-link location and a field chain at
  index 1 with no `C` equation (`ex_chainroot_base_fieldchain`);
- `ex_observe_not_extensional`: a missing region and an empty started family
  observe alike and are not equivalent;
- cyclic declarations: `ex_cyclic_constructor` (claim 3),
  `ex_cyclic_output_literal`, `ex_cyclic_call` (an infinite comprehension
  subtracted from a finite set), `ex_cyclic_start_invalid` and
  `ex_cyclic_fundef_invalid` (an infinite comprehension added: no valid
  node).

## Deferred obligations

D1–D3 were closed in milestone 2, and D4 is closed in milestone [3](CORRESPONDENCE-HISTORY.md#milestone-3) (reading [12](#reading-12),
`StoreView`).

| id | obligation | status |
|---|---|---|
| D5 | Derivation identity and computation for the typing judgments. | Implemented in [M4](CORRESPONDENCE-HISTORY.md#milestone-4) (Static typing, in the history file): rule-instance trees with per-rule adequacy (**K**) and the rule audit (**M**) for identity; `Typing_iff_tree` for derivability (**K**). Flow boundaries (def:uenv-flow) and static traces (def:aenv-traces, reading [34](CORRESPONDENCE-HISTORY.md#reading-34)) over trees implemented in [M5](CORRESPONDENCE-HISTORY.md#milestone-5). |
| D6 | Finite families against non-`⊢data` declarations. | Representation repaired in [M3.2](CORRESPONDENCE-HISTORY.md#d6-audit); claim 3 kernel-checked in [M4](CORRESPONDENCE-HISTORY.md#milestone-4) (`ex_cyclic_constructor`); typing derivations compare families pointwise (`LabelEq`, `TValid_proper`). Standing requirement, not an open item: a metatheorem that constructs a fresh atom must derive its avoidance condition from its own hypotheses, or report that the source does not supply one (reading [32](CORRESPONDENCE-HISTORY.md#reading-32)). |

## Not implemented

Nothing. The coverage table marks every unit of the document with formal
content implemented: 265 implemented, 0 partial, 0 outstanding, and 6 prose
units with no formal content (reading [761](CORRESPONDENCE-HISTORY.md#reading-761)). Earlier versions of this section
listed what remained at each milestone; the milestone sections of
[`CORRESPONDENCE-HISTORY.md`](CORRESPONDENCE-HISTORY.md) record when each unit
was implemented.

No later result has a placeholder or an admitted stub in the sources.

## Coverage

Every unit of `main-fragments/` (proofs aside), with its document label where
it has one. **implemented**: the unit is encoded and every result it states is
proved (**K**, **M** above); **partial**: part of the unit is encoded, as the
Rocq column says; **outstanding**: not implemented; **prose**: a remark with no
formal content to encode. `tools/rocq-check.py sources` fails if a unit has no
row or two, if a label differs from the document's, or if the implemented and
partial labels differ from those `SoCal/Index.v` indexes.

<!-- coverage:begin -->
| unit | label | status | Rocq |
|---|---|---|---|
| `(socal-design.tex) base sorts` | `def:base-sorts` | **implemented** | `Con`, `Ty`, `Var` |
| `grammar/gr-concrete-locations` | `gr:concrete-locations` | **implemented** | `cursor`, `IsCursor`, `IsCursor_unique_solution`, `LayoutCursorRec_iff` |
| `grammar/gr-datadecl` | `gr:datadecl` | **implemented** | `DataDecl`, `Decls` |
| `grammar/gr-env-ap` | `gr:environments-ap` | **implemented** | `Family`, `FamEq`, `AShape`, `AOfSort`; finite `FinFamily`, `fam_of_fin` |
| `grammar/gr-env-core` | `gr:environments-core` | **implemented** | `TEnv`, `LocSet`, `CEnv` |
| `grammar/gr-env-menv` | `gr:environments-menv` | **implemented** | `MEnv`, `MKeysTyped`, `MAtomsUnique`, `MWF` |
| `grammar/gr-env-regiontyped` | `gr:environments-regiontyped` | **implemented** | `AEnv`, `AState`, `AStateEq`, `AEnvEq`; finite `FinAEnv`, `aenv_of_fin` |
| `grammar/gr-environments-stor` | — | **implemented** | `RuntimeStoreWF` |
| `grammar/gr-evalctx` | `gr:evalctx` | **implemented** | `Ctx`, `fill`, `ctx_comp`, `ctx_depth` |
| `grammar/gr-functiondecl` | `gr:functiondecl` | **implemented** | `FunDecl` |
| `grammar/gr-locatedtypes-scheme` | `gr:locatedtypes` | **implemented** | `LTy`, `Scheme`, `sch_quant_locs` |
| `grammar/gr-locexpr` | `gr:locexpr` | **implemented** | `LocExpr` |
| `grammar/gr-paths-positions` | `gr:paths-positions` | **implemented** | `Key`, `Path`, `Pos`, `Loc`, `loc_root` |
| `grammar/gr-program-top` | `gr:program-top` | **implemented** | `Top` |
| `grammar/gr-termgrammar` | `gr:termgrammar` | **implemented** | `Val`, `Expr`, `Pat` |
| `grammar/gr-writelog-addrs-intro` | — | **implemented** | `snoc`, `addrs` |
| `grammar/gr-writelog-addrs` | — | **implemented** | `addrs`, `elem_of_addrs_snoc` |
| `grammar/gr-writelog-definition` | `wlog:positions` | **implemented** | `WLog`, `WriteOnce`, `WLog_nil`, `WLog_snoc`, `WLog_app_l` |
| `grammar/gr-writelog-intro` | — | **implemented** | `Event`, `Store` |
| `grammar/gr-writelog-productions` | `gr:writelog` | **implemented** | `Store` (a list), `snoc` |
| `definitions/def-admitted` | `def:admitted` | **implemented** | `ProgDeriv` (the root at `b`'s region and atom), `AdmittedWith`, `IsAdmitted`, `admitted_inv`, `admitted_typing`, `admitted_fun_domain`, `admitted_ScopeDisc_main` |
| `definitions/def-aenv-renaming` | `def:aenv-renaming` | **implemented** | the atom part: `am_fam` (returned atoms pointwise; paths, region keys and `φ` fixed), `am_state`, `am_aenv`; congruence, observation and the five operations (reading [100](CORRESPONDENCE-HISTORY.md#reading-100)). The region part: `rg_aenv` relabels region keys by the key image `kimg` (collisions explicit), families untouched; `rg_aenv_bij`, `rg_aenv_proper`, `Observe_rg`, `a_*_rg`, with [Θ] read at the renamed region (reading [105](CORRESPONDENCE-HISTORY.md#reading-105)) |
| `definitions/def-aenv-replacement` | `def:aenv-replacement` | **implemented** | `RepBy`, `DeepRep`, `AReplaces`, `AReplStar` (reading [298](CORRESPONDENCE-HISTORY.md#reading-298)) |
| `definitions/def-aenv-traces` | `def:aenv-traces` | **implemented** | reading [34](CORRESPONDENCE-HISTORY.md#reading-34): `Block`, `own_block`, `IsTrace`, `W`, `W_all`, `FirstRead`, `Flattens`, `traces_nonempty`, `trace_unique_casefree`, `flatten_kproj`; reading [44](CORRESPONDENCE-HISTORY.md#reading-44): `TracesFlatten`, `W_flat_iff`, `W_flat_all_iff`, `W_all_flat_iff`, `FirstRead_flat_iff` |
| `definitions/def-aenv` | `def:aenv-core` | **implemented** | `Observe`, `ObsAgree`, `APositions`, `a_insert`, `a_remove`, `a_start`, `a_point`, `a_desc`; finite `fin_*` |
| `definitions/def-allocpos` | `def:allocpos` | **implemented** | `AllocPos`, `alloc_positions` |
| `definitions/def-allocwf` | `def:allocwf` | **implemented** | `AllocWF` (awf:unstarted, awf:entry, awf:entry-written, awf:above-mark), `EntryWritten_iff_prose`, `AllocWF_proper` |
| `definitions/def-atom-renaming` | `def:atom-renaming` | **implemented** | the action on every occurrence, binding occurrences included: on syntax, environments, judgments, rule data and trees, the `am_*` action at `repl` (reading [100](CORRESPONDENCE-HISTORY.md#reading-100)); `lem_rename_atom`. The dynamic rules use opening instead (def:binder-opening); the two agree where no binder binds the atom (`atom_rename_textual`) (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), reading [754](CORRESPONDENCE-HISTORY.md#reading-754)) |
| `definitions/def-binder-opening` | `def:binder-opening` | **implemented** | atom opening `atom_rename`, region opening `region_rename`, simultaneous atom opening `rn (case_ren bs Lfs)` (lexical, an inner binder shadowing: `shadow`); `atom_rename_spec`, `region_rename_spec`; agreement with the renamings where no binder binds the name: `atom_rename_textual`, `region_rename_textual`, `case_reduct_textual`, and from def:singlybound `ls_binder_free`, `lr_binder_free`, `case_binder_free`; `exrc_shadow_atom`, `exrc_shadow_region`, `exrc_case_open` (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), reading [754](CORRESPONDENCE-HISTORY.md#reading-754)) |
| `definitions/def-avoids` | `def:avoids` | **implemented** | `BoundLR` (the `letloc`, `letregion` and clause-annotation binders, no variable), `OccAvoid`, `NamesAvoid`; every object the definition names: map entries key and value (`tenv_entry_avoids`, `cenv_entry_avoids`, `theta_entry_avoids`, `menv_entry_avoids`, `aenv_entry_avoids`, `obs_entry_avoids`), set members (`member_avoids`), location-substitution sources and targets (`ls_source_avoids`, `ls_target_avoids`), region-substitution sources and targets (`rs_source_avoids`, `rs_target_avoids`); paths name nothing (`pos_names_extend`, `loc_avoids_extend`); bridges `TargetAvoids_iff`, `Avd_iff`, `AvdE_iff`, `TAvoid_iff`, `LSApplicable_iff`, `ObjAvoids_iff` (readings [731](CORRESPONDENCE-HISTORY.md#reading-731)–[732](CORRESPONDENCE-HISTORY.md#reading-732)); a single location or region (`loc_avoids`, `region_avoids`; reading [738](CORRESPONDENCE-HISTORY.md#reading-738)) |
| `definitions/def-call-output-bounds` | `def:call-output-bounds` | **implemented** | `OutIdx`, `OutDefined`, `WrittenIndexBound`, `PendingSeparation` (relational, no defaults); `wib_iff`, `wib_iff_defined` (readings [275](CORRESPONDENCE-HISTORY.md#reading-275)–[276](CORRESPONDENCE-HISTORY.md#reading-276)) |
| `definitions/def-cell-address` | `def:cell-address` | **implemented** | `Addr` |
| `definitions/def-cfgwf` | `def:cfgwf` | **implemented** | `CfgWFAt` (the witness), `CfgWF`, `CfgFormation`, eliminations; the witness is clause-complete (`CfgWFAt_clause_complete`) |
| `definitions/def-chainroot` | `def:chainroot` | **implemented** | `ChainRoot`, `ChainRootSeq`, `ChainRoot_functional`, `ChainRoot_iff_seq` |
| `definitions/def-clause-complete` | `def:clause-complete` | **implemented** | `ClauseComplete`, `case_clauses` |
| `definitions/def-coherent-context` | `def:coherent-context` | **implemented** | `LtyCoherent`, `CoherentCtx`, `LtyCoherent_TyAt`, `CoherentUnder` |
| `definitions/def-constraint-realizability` | `def:creal` | **implemented** | `Realizes` (four branches), `CReal`, `Realizes_*_iff`, `AllZero_iff_IsZeroCursor` |
| `definitions/def-construction-ancestry` | `def:construction-ancestry` | **implemented** | `ConstrAncestor` (reading [347](CORRESPONDENCE-HISTORY.md#reading-347)) |
| `definitions/def-consumed-locations` | `def:consumed-locations` | **implemented** | `node_consumed`, `consumed`, `node_consumed_Data`, `consumed_val`, `consumed_App`, `consumed_occurrences`, `consumed_subtree` (readings [201](CORRESPONDENCE-HISTORY.md#reading-201)–[202](CORRESPONDENCE-HISTORY.md#reading-202)) |
| `definitions/def-consumption-succession` | `def:consumption-succession` | **implemented** | `ConsSucc` (inductive, over actual chain-site consumers; factored-field consumption adds none) (reading [483](CORRESPONDENCE-HISTORY.md#reading-483)) |
| `definitions/def-ctors-typeoffield` | `def:ctors-typeoffield` | **implemented** | `InCtors`, `TypeOfField`, `type_of_field` |
| `definitions/def-cursor-ops` | `def:cursor-ops` | **implemented** | `tag_next`, `replace`, `proj`, `root_at`, `cell` |
| `definitions/def-declared-annotations` | `def:declared-annotations` | **implemented** | `AnnDeclared`, `SchemeDeclared`, `DeclaredAnn`, `ann_tys`, `AnnDeclared_iff`, `DeclaredAnn_dec` |
| `definitions/def-derivation` | `def:derivation` | **implemented** | traversals (`vtree`, `Valid`); typing derivations (`rtree TLabel`, `TValid`, `Derives`, `judg_theta`), node occurrences (`subtree_at`, `role_at`); equivalent in derivability to the inductive judgments by `VWF_iff_tree` and `Typing_iff_tree` |
| `definitions/def-evalfocus` | `def:evalfocus` | **implemented** | `focus`, `max_ctx`, `decomposition_unique` |
| `definitions/def-factored` | `def:factored` | **implemented** | `InFac`, `InSelf`, `fac_keys` |
| `definitions/def-fieldchain` | `def:fieldchain` | **implemented** | `FieldChain`, `FieldChain_one` |
| `definitions/def-fieldlinks` | `def:fieldlinks` | **implemented** | `InFieldLinks` |
| `definitions/def-fresh-core` | `def:fresh-core` | **implemented** | `Name`, `Fresh`, `*_names`, `expr_binders`, `expr_fv`, `expr_calls`, `AEnvOcc`, `AFresh` |
| `definitions/def-fresh-dynamic` | `def:fresh-dynamic` | **implemented** | `FreshForTransition`, `FreshPicks`, `fresh_transition_iff`, `fresh_picks_exist` |
| `definitions/def-freshen` | `def:freshen` | **implemented** | `freshen`, `freshen_defined`, `freshen_binders`, `freshen_alpha`, `freshen_free`; fresh distinct picks: `FreshPicks`, `fresh_picks_exist`, `dapp_avoidance`; defined on clause-distinct bodies: `freshen` is a total helper and D-App's `ClND` premise restricts its use to the definition's domain, which typing supplies (`fundef_nodup`); on that domain the earlier- and later-binder readings coincide (`freshen_fm_agree`) (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), reading [756](CORRESPONDENCE-HISTORY.md#reading-756)) |
| `definitions/def-front` | `def:front` | **implemented** | `Front` (relational), `Front_functional`, `Front_pending`, `Front_traversal`, `Front_failed`; existence at every location `M` resolves, at a write-once store, with no other hypothesis: `Front_total`, exact domain `Front_defined_iff`, unique existence `Front_exists_unique` (`⊢data`, distinct key atoms), computed by `front_of` (`Front_front_of`); from the constructive decision of traversal existence `VWF_decide`/`TyAt_VWF_dec` (`traversals`, `trav_sound`, `trav_complete`, `traversals_nil_iff`; milestone [89](CORRESPONDENCE-HISTORY.md#milestone-89), readings [746](CORRESPONDENCE-HISTORY.md#reading-746)–[752](CORRESPONDENCE-HISTORY.md#reading-752)) |
| `definitions/def-function-lookup` | `def:function-lookup` | **implemented** | `FunctionLookup`, `function_lookup` |
| `definitions/def-grounded` | `def:grounded` | **implemented** | `StaticOcc`, `Grounded`, `Grounded_proper`, `grounded_FreshCtx`, `grounded_transition_fresh`, `grounded_atoms_finite` |
| `definitions/def-inert-restriction` | `def:inert-restriction` | **implemented** | `InertJ`, `Unresolved`, `InertRestriction`, `restriction_node` (readings [356](CORRESPONDENCE-HISTORY.md#reading-356)–[357](CORRESPONDENCE-HISTORY.md#reading-357)) |
| `definitions/def-let-descent` | `def:let-descent` | **implemented** | `LetPath` (each link a T-Let node to its child 0), `LetDescent`; `descent_let_descent` |
| `definitions/def-lexical-scope` | `def:lexical-scope` | **implemented** | scope and shadowing as `rn`'s `shadow` and `FreeIn`; binding groups as a clause's `binder_names`; clause-distinct terms `ClND`, `ClPat`, computed `clnd` (`clnd_spec`, `ClND_dec`); typed terms are clause-distinct (`typing_clnd`, `expr_clnd`, `fundef_nodup`); kept by a permutation (`ClND_pm`) (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), reading [755](CORRESPONDENCE-HISTORY.md#reading-755)) |
| `definitions/def-local-provenance` | `def:local-provenance` | **implemented** | `LocallyProvided`, `AtomLocal`, `RegionLocal`, `LocLocal` (reading [347](CORRESPONDENCE-HISTORY.md#reading-347)) |
| `definitions/def-locsubst` | `def:locsubst` | **implemented** | `LocSubst`, `LSWF`, `ls_loc`, `ls_lty`, `ls_expr` and their equations (reading [48](CORRESPONDENCE-HISTORY.md#reading-48)); the actions on static and allocation environments at one root (`sl_*`, readings [134](CORRESPONDENCE-HISTORY.md#reading-134)–[135](CORRESPONDENCE-HISTORY.md#reading-135)); at several roots on variable environments and location sets (`ls_tenv`, `ls_locset`); relocations (`IsRelocation`, `lm_*` and their laws) and `ls_relocation` (readings [733](CORRESPONDENCE-HISTORY.md#reading-733)–[736](CORRESPONDENCE-HISTORY.md#reading-736)); `Cσ` at injectivity on `dom C` (`LSCInj`, `ls_cenv_def`, `ls_cenv_binding`, `ls_cenv_dom`, `ls_cenv_lookup_Some`/`_None`, `ls_cenv_collision`, `sl_cenv_def`) and `Aσ` at prefix separation (`PrefixSep`, `ls_aenv_def`, `ls_aenv_lookup`, `ls_hit_spec`, `ls_under_unique`, `ls_tgt_under`, `ls_tgt_off`, `ls_aenv_sl`, `sl_self_mismatch`, `ls_aenv_observe_moved`/`_off`) at any number of roots (readings [738](CORRESPONDENCE-HISTORY.md#reading-738)–[745](CORRESPONDENCE-HISTORY.md#reading-745)) |
| `definitions/def-mresolve` | `def:mresolve` | **implemented** | `MRes` |
| `definitions/def-multistep` | `def:multistep` | **implemented** | `Steps = rtc Step` (reading [54](CORRESPONDENCE-HISTORY.md#reading-54)); MS-Refl and MS-Step are `rtc`'s constructors, `ms_refl`, `ms_step` (milestone [74](CORRESPONDENCE-HISTORY.md#milestone-74), reading [645](CORRESPONDENCE-HISTORY.md#reading-645)) |
| `definitions/def-mustagree` | `def:mustagree` | **implemented** | `OwnRead`, `OwnWrite`, `Asym`, `MustAgree`, `MustAgree_rel`; reading [44](CORRESPONDENCE-HISTORY.md#reading-44): `MustAgreeWith`, `MustAgree_With_W`, `MustAgreeWith_ext`, `MustAgree_flat`, `MustAgree_enum` |
| `definitions/def-name-permutation` | `def:name-permutation` | **implemented** | three bijections with two-sided inverses, no support restriction: `NamePerm`, `perm_inv`, `perm_id`, `perm_comp`, `perm_of_bij`; `FixesFuns`, a separate predicate; the action on names, syntax (function names kept), schemes, declarations, programs, bootstrap data, supplies, addresses, events, the store, families (pointwise), states, Θ, Γ, C, A, M (key and value together), Σ, N, U, judgments, rule data, labels and trees (`pm_*`); exact lookup, round-trip, identity and composition laws (`Results/PermLaws.v`) (reading [710](CORRESPONDENCE-HISTORY.md#reading-710)); the runtime laws: the store's events, order and stamps, traversals and read sets, resolution, allocation relations (`Results/PermStore.v`) (reading [715](CORRESPONDENCE-HISTORY.md#reading-715)) |
| `definitions/def-packs` | `def:packs` | **implemented** | `Packs`, `PacksChild`, `Packs_wf` |
| `definitions/def-pathsof` | `def:pathsof` | **implemented** | `PathOf`, `paths_of`, `paths_of_spec`, `PathOf_length_bound` |
| `definitions/def-pending-update` | `def:pending-update` | **implemented** | `PendUp`, its nine rows by `PendRow` (reading [347](CORRESPONDENCE-HISTORY.md#reading-347)); reading a row off an arbitrary `BasicStep` is encoded at D-App only (`dapp_sd`) |
| `definitions/def-poschain` | `def:poschain` | **implemented** | `Pred`, `PosChain` (singleton included), `FieldPosChain`, `FieldJoined` |
| `definitions/def-program-region-typing-environment` | `def:program-region-typing-environment` | **implemented** | `Boot`, `BRel`, `b_pairs`, `Consistent`, `IsProgTheta`, `program_theta`, `program_theta_defined`, `program_theta_lookup`, `IsProgTheta_unique`, `program_theta_dom`, `program_theta_boot` |
| `definitions/def-readdepth` | `def:readdepth` | **implemented** | `UseAt`, `ReadAt` on traversal trees (reading [315](CORRESPONDENCE-HISTORY.md#reading-315)) |
| `definitions/def-readset` | `def:readset` | **implemented** | `reads` |
| `definitions/def-reduct-package` | `def:reduct-package` | **implemented** | `ReductPackageAt`, `ReductPackage`, with the step's data an explicit `StepData` (reading [348](CORRESPONDENCE-HISTORY.md#reading-348)); `StepData` is computed from the step at D-App only |
| `definitions/def-region-environment-adequacy` | `def:region-environment-adequacy` | **implemented** | terms: `LocAdq`, `ValAdq`, `LtyAdq`, `LeAdq`, `ExprAdq`, `PatAdq`; judgments: `AdqFrame`, `Adequate`, `judg_frame`; `typed_adequate` |
| `definitions/def-region-location-sorts` | `def:region-location-sorts` | **implemented** | `Atom`, `Region` |
| `definitions/def-region-renaming` | `def:region-renaming` | **implemented** | the action on every occurrence, `start R` and `letregion` binders included: the `rg_*` action at `rrepl`, `Θ` by `theta_ext` (old entry kept, copied to `R_f`) and read top-down through `child_theta` (reading [105](CORRESPONDENCE-HISTORY.md#reading-105)); `lem_subst_reg`. D-LetRegion uses opening instead; the two agree where no `letregion` binds the region (`region_rename_textual`, reading [107](CORRESPONDENCE-HISTORY.md#reading-107)) (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), reading [754](CORRESPONDENCE-HISTORY.md#reading-754)) |
| `definitions/def-region-typing-environment-order` | `def:region-typing-environment-order` | **implemented** | `ThetaExt` |
| `definitions/def-region-typing-environment` | `def:region-typing-environment` | **implemented** | `Theta` |
| `definitions/def-rooted` | `def:rooted` | **implemented** | `RootedAt`, `Rooted`, `Rooted_iff` (reading [361](CORRESPONDENCE-HISTORY.md#reading-361)) |
| `definitions/def-settled` | `def:settled` | **implemented** | `Discharged`, `DischargedOutright` |
| `definitions/def-singlybound` | `def:singlybound` | **implemented** | `sites`, `sites_partition`, `sb_atoms`, `sb_regions`, `MainScope`, `DeclScope`, `SinglyBoundAgainst`, `SinglyBound`, `SinglyBound_ScopeDisc_main`, `SinglyBound_ScopeDisc_body` |
| `definitions/def-sources` | `def:sources` | **implemented** | `le_source`, `InSources` |
| `definitions/def-step-ready` | `def:step-ready` | **implemented** | `StepReadyAt`, `StepReady` (`MWF` the explicit ambient formation), `step_ready_descent`, `step_ready_cfgwf` |
| `definitions/def-step-renaming` | `def:step-renaming` | **implemented** | read off the actual step (milestone [66](CORRESPONDENCE-HISTORY.md#milestone-66), reading [575](CORRESPONDENCE-HISTORY.md#reading-575): `StepRenOf`, existence, uniqueness); every package's `sd_ren` agrees with it (milestone [67](CORRESPONDENCE-HISTORY.md#milestone-67), reading [586](CORRESPONDENCE-HISTORY.md#reading-586): `sr_ren`, `step_meta_ren`); at D-Ctx the inner contraction's |
| `definitions/def-storeview` | `def:storeview` | **implemented** | `Lookup`, `TagAt`, `written_at`, `Stamp`, `cells`, `max_idx`, `store_dom` |
| `definitions/def-storewf` | `def:storewf` | **implemented** | `StoreWF` (fourteen clauses: `Complete`, `CReal`, `AllocWF`, `Nursery`, `ClaimsWalk`, `ClaimsCover`, `ClaimsDisjoint`, `Chains`, `EntryMax`, `NodeOrder`, `CursorCut`, `Straddler`, `MemberFront`, `NurseryCross`), `StoreWFDomain`; the nested `EndOf`, `MemberReads`, `MemBoundary`; `front_at_entry`, domain lemmas; member-front read at every boundary and frontier witness, the existential reading `MemberFrontSome` equivalent under store well-formedness (`MemberFront_iff`, readings [281](CORRESPONDENCE-HISTORY.md#reading-281)–[283](CORRESPONDENCE-HISTORY.md#reading-283)) |
| `definitions/def-typeat` | `def:typeat` | **implemented** | `TypeAt`, `type_at`, `TypeAt_unique_solution` |
| `definitions/def-uenv-flow` | `def:uenv-flow` | **implemented** | `Bnd`, `HasBnd`, `Gen`, `Flow`, `Comparable`, `JComparable`, `Chain`, `Branch` |
| `definitions/def-value-substitution` | `def:value-subst` | **implemented** | capture-avoiding instance: `CaSubst`; clash: the negation of `NoCapture`; plain replacement `vsub`; the representative `osub`: `osub_nocapture`, `osub_CaSubst`, `casub_unique`, `osub_binders_fresh`, `osub_binders_pointwise`, `osub_changed_binders`; α as defined: `casub_empty_alpha`, `casub_unique_empty` (milestone [92](CORRESPONDENCE-HISTORY.md#milestone-92), readings [762](CORRESPONDENCE-HISTORY.md#reading-762)–[763](CORRESPONDENCE-HISTORY.md#reading-763)); results `VResult` with `RenamedApart`, `osub_result`, `vresult_alpha`, exactness without a clash `vresult_nocapture_exact` (`alpha_eq_binders`), `ex_raw_exact_noclash`, `ex_raw_renamed_apart` (milestone [93](CORRESPONDENCE-HISTORY.md#milestone-93), readings [766](CORRESPONDENCE-HISTORY.md#reading-766)–[767](CORRESPONDENCE-HISTORY.md#reading-767); `RenamedApart` matches the renamed-binder rule the definition states, milestone 94, reading [767](CORRESPONDENCE-HISTORY.md#reading-767) amended); at a clash `Step` admits one of the source's results per choice of picks, a strict subset, all α-equivalent (reading [768](CORRESPONDENCE-HISTORY.md#reading-768)); defined on clause-distinct subjects by the rules' `ClND` premises; `exrc_plain_captures`, `exrc_capture_var`, `exrc_capture_atom`, `exrc_capture_region` (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), reading [757](CORRESPONDENCE-HISTORY.md#reading-757)) |
| `definitions/def-wfdecl` | `def:wfdecl` | **implemented** | `WfDecl` |
| `definitions/def-wfinv` | `def:wfinv` | **implemented** | `WfInv`, `WfInv_proper` |
| `definitions/def-writes-forward` | `def:writes-forward` | **implemented** | `WritesForward` (reading [347](CORRESPONDENCE-HISTORY.md#reading-347)) |
| `definitions/def-zerocursor` | `def:zerocursor` | **implemented** | `IsZeroCursor`, `zero_cursor`, `zero_cursor_spec`, `zero_cursor_eqn` |
| `rules/static/rule-tapp` | — | **implemented** | `RApp`, `Rule_App`, `Prems_App`, `T_App`, `adequacy_App` |
| `rules/static/rule-tcase` | — | **implemented** | `RCase`, `Rule_Case`, `Prems_Case`, `T_Case`, `adequacy_Case` |
| `rules/static/rule-tdataconstructor` | — | **implemented** | `RData`, `Rule_Data`, `Prems_Data`, `T_Data`, `adequacy_Data` |
| `rules/static/rule-tfunctiondef` | — | **implemented** | `RFunDef`, `Rule_FunDef`, `Prems_FunDef`, `T_FunDef`, `adequacy_FunDef` |
| `rules/static/rule-tlet` | — | **implemented** | `RLet`, `Rule_Let`, `Prems_Let`, `T_Let`, `adequacy_Let` |
| `rules/static/rule-tletloc-advfield` | — | **implemented** | `RField`, `Rule_Field`, `Prems_Field`, `T_Field`, `adequacy_Field` |
| `rules/static/rule-tletloc-advtags` | — | **implemented** | `RTags`, `Rule_Tags`, `Prems_Tags`, `T_Tags`, `adequacy_Tags` |
| `rules/static/rule-tletloc-after` | — | **implemented** | `RAfter`, `Rule_After`, `Prems_After`, `T_After`, `adequacy_After` |
| `rules/static/rule-tletloc-start` | — | **implemented** | `RStart`, `Rule_Start`, `Prems_Start`, `T_Start`, `adequacy_Start` |
| `rules/static/rule-tletregion` | — | **implemented** | `RLetRegion`, `Rule_LetRegion`, `Prems_LetRegion`, `T_LetRegion`, `adequacy_LetRegion` |
| `rules/static/rule-tpattern` | — | **implemented** | `RPattern`, `Rule_Pattern`, `Prems_Pattern`, `T_Pattern`, `adequacy_Pattern` |
| `rules/static/rule-tprogram` | — | **implemented** | `RProgram`, `Rule_Program`, `Prems_Program`, `T_Program`, `adequacy_Program` |
| `rules/static/rule-tvar-tconcreteloc` | — | **implemented** | `RVar`, `RConcLoc`, `Rule_Var`, `Rule_ConcLoc`, `T_Var`, `T_ConcLoc` |
| `rules/dynamic/rule-dapp` | `rule:dapp` | **implemented** | `D_App`, `inv_app`, `app_step_guards`, `app_casubst`, `app_vresult` (at the step's lookup, fresh picks and `freshen sup e = Some e1`, the reduct is the plain replacement, the only def:value-subst result, on raw terms: `dapp_avoidance`'s no capture), `app_prepare`, `function_lookup_agree`; definedness premises: distinct parameters (`vec_subst`), well-formed σ with distinct quantified atoms (`LSWF`), clause-distinct body (`ClND`); progress supplies them from T-FunctionDef (`step_app`); no step at the raw cases (`exfm_dup_param`, `exrc_dup_quant`, `exrc_dup_nested_app`) (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), readings [756](CORRESPONDENCE-HISTORY.md#reading-756)–[760](CORRESPONDENCE-HISTORY.md#reading-760)) |
| `rules/dynamic/rule-dcase` | `rule:dcase` | **implemented** | `D_Case`, `inv_case`, `case_step_guards`, `case_result`, `case_vresult` (milestone [93](CORRESPONDENCE-HISTORY.md#milestone-93), reading [768](CORRESPONDENCE-HISTORY.md#reading-768); at a clash one of the source's results per choice of `L⃗_f`, all α-equivalent), `step_menv`; the annotation atoms opened lexically (`rn (case_ren …)`), then the value substitution (`osub`); definedness premises: distinct annotation atoms, distinct variables (`vec_subst`), clause-distinct branch (`ClND`), hence a clause-distinct opened branch (`ClND_case_subject`, milestone [92](CORRESPONDENCE-HISTORY.md#milestone-92)); progress supplies them from T-Pattern (`step_case`); from a well-formed configuration the reduct is `vsub θ (rn …)` exactly (`cfg_dcase_exact`); raw cases `exrc_dup_clause_var`, `exrc_dup_clause_atom`, `exrc_case_open`, `exrc_case_region` (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), readings [754](CORRESPONDENCE-HISTORY.md#reading-754)–[760](CORRESPONDENCE-HISTORY.md#reading-760)) |
| `rules/dynamic/rule-dctx` | `rule:dctx` | **implemented** | `BasicStep` (indexed by the context), `Step` (`D_Ctx`), `Steps`, `step_inv` |
| `rules/dynamic/rule-ddataconstructor` | — | **implemented** | `D_Data`, `inv_data`, `step_store` |
| `rules/dynamic/rule-dletloc-advfield` | — | **implemented** | `D_Field`, `inv_field`; the continuation opened lexically (`atom_rename`, def:binder-opening) (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), reading [754](CORRESPONDENCE-HISTORY.md#reading-754)) |
| `rules/dynamic/rule-dletloc-advtags` | — | **implemented** | `D_Tags`, `inv_tags`; the continuation opened lexically (`atom_rename`) (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), reading [754](CORRESPONDENCE-HISTORY.md#reading-754)) |
| `rules/dynamic/rule-dletloc-after` | — | **implemented** | `D_After`, `inv_after`; the continuation opened lexically (`atom_rename`) (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), reading [754](CORRESPONDENCE-HISTORY.md#reading-754)) |
| `rules/dynamic/rule-dletloc-start` | — | **implemented** | `D_Start`, `inv_start`, `start_zero_cursor_step`, `start_cursor_zero`; the continuation opened lexically (`atom_rename`); shadowing: `exrc_shadow_atom` (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), reading [754](CORRESPONDENCE-HISTORY.md#reading-754)) |
| `rules/dynamic/rule-dletregion` | — | **implemented** | `D_LetRegion`, `inv_letregion`, `step_theta`; the body opened lexically (`region_rename`); shadowing: `exrc_shadow_region` (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), reading [754](CORRESPONDENCE-HISTORY.md#reading-754)) |
| `rules/dynamic/rule-dletval` | — | **implemented** | `D_LetVal`, `inv_letval`, `letval_step_iff`, `letval_result`, `letval_vresult` (milestone [93](CORRESPONDENCE-HISTORY.md#milestone-93), reading [768](CORRESPONDENCE-HISTORY.md#reading-768); at a clash one of the source's results, which are all α-equivalent); the contractum is the representative `osub` of def:value-subst (reading [757](CORRESPONDENCE-HISTORY.md#reading-757)): the plain replacement without a clash (`osub_nocapture`), a capture-avoiding instance with footprint-fresh binders otherwise (`osub_CaSubst`, `osub_binders_fresh`); definedness premise `ClND e2`, supplied by typing in progress; from a well-formed configuration the reduct is `vsub {[x := v]} e₂` exactly, `v` a location (`cfg_letval_exact`); raw cases `exrc_capture_var`, `exrc_capture_atom`, `exrc_capture_region`, `exrc_dup_nested_letval` (milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91)) |
| `rules/dynamic/rule-vwfdata` | `rule:vwfdata` | **implemented** | `VWF`, `vinst`, `InstOK`, `Valid`, `VWF_iff_tree` |
| `results/cor-call-cone-agreement` | `cor:call-cone-agreement` | **implemented** | `cor_call_cone_agreement` (`CallConeAgreement`, both halves; milestone [70](CORRESPONDENCE-HISTORY.md#milestone-70), reading [614](CORRESPONDENCE-HISTORY.md#reading-614)) |
| `results/cor-claim-removal-first` | `cor:claim-removal-first` | **implemented** | `cor_claim_removal_first` (readings [224](CORRESPONDENCE-HISTORY.md#reading-224)–[225](CORRESPONDENCE-HISTORY.md#reading-225)) |
| `results/cor-claim-removal-nominated` | `cor:claim-removal-nominated` | **implemented** | `cor_claim_removal_nominated`, `IntroAt_out` (readings [224](CORRESPONDENCE-HISTORY.md#reading-224)–[225](CORRESPONDENCE-HISTORY.md#reading-225)) |
| `results/cor-claim-removal-reader-first` | `cor:claim-removal-reader-first` | **implemented** | `cor_claim_removal_reader_first` (readings [224](CORRESPONDENCE-HISTORY.md#reading-224)–[225](CORRESPONDENCE-HISTORY.md#reading-225)) |
| `results/cor-constructor-frontier-clear-post` | `cor:constructor-frontier-clear-post` | **implemented** | at the exact append, the new address and tag, other positions unchanged, `i < f(ε)`, the all-path bound against the appended store's `MaxIdx`, tied to the actual D-DataConstructor step: `cor_constructor_frontier_clear_post`, `cfc_post`, `cfc_post_step` (reading [523](CORRESPONDENCE-HISTORY.md#reading-523)) |
| `results/cor-rooted-nursery-keyed` | `cor:rooted-nursery-keyed` | **implemented** | `cor_rooted_nursery_keyed` (reading [362](CORRESPONDENCE-HISTORY.md#reading-362)) |
| `results/cor-unkeyed-not-settled` | `cor:unkeyed-not-settled` | **implemented** | `cor_unkeyed_not_settled` (reading [349](CORRESPONDENCE-HISTORY.md#reading-349)) |
| `results/lem-advance-claim-below` | `lem:advance-claim-below` | **implemented** | `lem_advance_claim_below_tags`, `lem_advance_claim_below_after` (the source's hypotheses through lem:claim-descends; the node at its address, its inputs the root's; conclusion `AdvBound`: all three parts with resolutions, ends, a constructed frontier witness and projections exhibited, and at every witness); `fr_down`, `fr_direct`, `fr_b3`, `tags_core`, `tg_b1` (readings [447](CORRESPONDENCE-HISTORY.md#reading-447)–[455](CORRESPONDENCE-HISTORY.md#reading-455)) |
| `results/lem-aenv-domain-grows` | `lem:aenv-domain-grows` | **implemented** | `lem_aenv_domain_grows`, `aenv_domain_incl` |
| `results/lem-after-confined` | `lem:after-confined` | **implemented** | `lem_after_confined` (items 1–3, the seeded family at R_f's own Θ), `after_confined_flow`, `after_confined_sub`, `after_entry_only` (item 2 at every node) (reading [480](CORRESPONDENCE-HISTORY.md#reading-480)) |
| `results/lem-allocpos-cone` | `lem:allocpos-cone` | **implemented** | `lem_allocpos_cone` (the union; `⊇` under the location map's formation condition, `⊆` for any map), `allocpos_mono_map`, `allocpos_mono_keys`, `allocpos_cursor_indep` (well-formed maps), `keycone_nested`, `allocpos_nested` (reading [400](CORRESPONDENCE-HISTORY.md#reading-400)) |
| `results/lem-allocpos-step` | `lem:allocpos-step` | **implemented** | at every instance of the five rules, under any enclosing context (`BasicStep`'s own `E`), each item with the step's own cursor and map data (milestone [77](CORRESPONDENCE-HISTORY.md#milestone-77), readings [665](CORRESPONDENCE-HISTORY.md#reading-665)–[666](CORRESPONDENCE-HISTORY.md#reading-666)): item start `allocpos_step_start` (the union from the step alone; disjointness at `A` with `ObsAt A (R.ε) φ` and awf:unstarted, `AwfUnstarted`); items tags, field `allocpos_step_tags`, `allocpos_step_field`; item after `allocpos_step_after`, at any annotation type (`lem_allocpos_step_after_gen`, `vwf_proj_domain`); item case `allocpos_step_case` (under `MKeysTyped M`, the formation condition the source's proof reads); the whole lemma `lem_allocpos_step` (`AllocPosMoves`), at a contextual `Step` `lem_allocpos_step_ctx`; the explicit-update items of milestones [47](CORRESPONDENCE-HISTORY.md#milestone-47)–[56](CORRESPONDENCE-HISTORY.md#milestone-56) (`lem_allocpos_step_start`, `_start_disjoint`, `_tags`, `_field`, `_after` at the position's own type, `_case`) remain |
| `results/lem-ancestor-clear` | `lem:ancestor-clear` | **implemented** | at a T-DataConstructor node of a claim-descends derivation, every member boundary at a proper prefix projected to the destination at or below its root index, witnesses exhibited, pending and consumable readings: `ancestor_entry`, `ancestor_clear_core`, `ancestor_clear_pending`, `ancestor_clear_consumable`, `lem_ancestor_clear` (reading [537](CORRESPONDENCE-HISTORY.md#reading-537)) |
| `results/lem-ancestry-bound` | `lem:ancestry-bound` | **implemented** | from swf:constraints, write-once and the map's sort; the shapes, the chain bound, the prefix equality, the composition: `ancestry_bound_core`, `ancestry_bound_proj`, `lem_ancestry_bound` (reading [536](CORRESPONDENCE-HISTORY.md#reading-536)) |
| `results/lem-annotations-coherent` | `lem:annotations-coherent` | **implemented** | `lem_annotations_coherent` (both parts: `AnnCoherent`), `binder_coherent`, `CoherentUnder_letregion` |
| `results/lem-body-after` | `lem:body-after` | **implemented** | `lem_body_after` (T-FunctionDef, clause-complete body): every After argument on the result atom or on an atom an actual `letloc` occurrence of the body binds (an address, and `expr_letlocs`); address-level `after_provenance`, `body_after_core`; the census `consumable_prov` with `Nursery.pending_prov` (milestone [81](CORRESPONDENCE-HISTORY.md#milestone-81), reading [699](CORRESPONDENCE-HISTORY.md#reading-699)) |
| `results/lem-body-local-regions` | `lem:body-local-regions` | **implemented** | general form `node_keys` (both directions, every address, inputs), one premise `child_keys`, enclosing binders `enclosing_letregions`, outputs `node_keys_out`, `letregion_exit`; function-body form `lem_body_local_regions`, `lem_body_local_regions_enclosing` (milestone [81](CORRESPONDENCE-HISTORY.md#milestone-81), reading [698](CORRESPONDENCE-HISTORY.md#reading-698)) |
| `results/lem-call-disjoint` | `lem:call-disjoint` | **implemented** | `lem_call_disjoint` (source hypotheses, `⊢data` unused), `lem_call_disjoint_core`, `call_disjoint_core` (readings [228](CORRESPONDENCE-HISTORY.md#reading-228)–[230](CORRESPONDENCE-HISTORY.md#reading-230)) |
| `results/lem-call-order` | `lem:call-order` | **implemented** | items 1–4 at any boundary (`call_order_prov` with a branch- and interval-local binder exclusion, `call_order_removal` with leastness and `PostN`'s shape, `call_order_entry`, `call_order_pending_entry` over every witnessing sequence) and at a T-App's input as the source states them (`lem_call_order_prov`, `_removal`, `_entry`, `_pending_entry`) (milestone [78](CORRESPONDENCE-HISTORY.md#milestone-78), readings [677](CORRESPONDENCE-HISTORY.md#reading-677)–[680](CORRESPONDENCE-HISTORY.md#reading-680)) |
| `results/lem-call-output-stable` | `lem:call-output-stable` | **implemented** | milestone [68](CORRESPONDENCE-HISTORY.md#milestone-68), readings [594](CORRESPONDENCE-HISTORY.md#reading-594)–[597](CORRESPONDENCE-HISTORY.md#reading-597): `lem_call_output_stable`, `call_output_root`, `call_theta_agree`, `call_theta_nodes` (sort-free; read at the root Θ) |
| `results/lem-call-safety-b` | `lem:call-safety-b` | **implemented** | `lem_call_safety_b`, `call_safety_b_core` (premise 6 alone) (reading [278](CORRESPONDENCE-HISTORY.md#reading-278)) |
| `results/lem-call-safety` | `lem:call-safety` | **implemented** | `lem_call_safety`, `call_safety_core` (the clauses read), `call_out_cursor`, `call_safety_cfg` (at a configuration's call node) (readings [277](CORRESPONDENCE-HISTORY.md#reading-277), [280](CORRESPONDENCE-HISTORY.md#reading-280)) |
| `results/lem-cenv` | `lem:cenv` | **implemented** | `cenv_child`, `cenv_fundef`, `cenv_program` (rule by rule), `lem_cenv` (along a derivation, with the enclosing addresses), `letloc_not_rootC`, `root_entry` (reading [226](CORRESPONDENCE-HISTORY.md#reading-226)) |
| `results/lem-chain-dense` | `lem:chain-dense` | **implemented** | `lem_chain_dense` (the source's hypotheses), `chain_dense_core`, `chain_dense_defined` (reading [287](CORRESPONDENCE-HISTORY.md#reading-287)) |
| `results/lem-chain-forward` | `lem:chain-forward` | **implemented** | `lem_chain_forward` (both items), `succ_index_le`, `chain_links_defined` (reading [302](CORRESPONDENCE-HISTORY.md#reading-302)) |
| `results/lem-chain-walk` | `lem:chain-walk` | **implemented** | `lem_chain_walk` (the source's hypotheses at an actual T-DataConstructor node, its local Θ agreeing at the destination's region), `chain_walk_dest`, `chain_walk_append` (the setup), `chain_walk_tree` with `ChainTree` (the constructed VWF-Data tree over the appended store: rule data, sequences at the chain and child locations, ordered children valid at the old store, endpoints), `chain_tree_kids` (readings [428](CORRESPONDENCE-HISTORY.md#reading-428)–[432](CORRESPONDENCE-HISTORY.md#reading-432)) |
| `results/lem-claim-ascent` | `lem:claim-ascent` | **implemented** | `lem_claim_ascent` (the source's hypotheses), `ascent_core`, `sites_exclusive` (reading [295](CORRESPONDENCE-HISTORY.md#reading-295)) |
| `results/lem-claim-below` | `lem:claim-below` | **implemented** | `lem_claim_below` (the source's hypotheses; all three conclusions with witnesses), `claim_below_core`, `claim_below_cfg` (at a configuration's call node); the local relation `UC`, `UReach` (readings [307](CORRESPONDENCE-HISTORY.md#reading-307)–[314](CORRESPONDENCE-HISTORY.md#reading-314)) |
| `results/lem-claim-descends` | `lem:claim-descends` | **implemented** | `lem_claim_descends` (every conclusion, with the closing consequences), `descends_closing`, `claim_descends_sequence`, `descends_core`, `chain_step` (readings [294](CORRESPONDENCE-HISTORY.md#reading-294), [305](CORRESPONDENCE-HISTORY.md#reading-305)) |
| `results/lem-claim-removal-branch` | `lem:claim-removal-branch` | **implemented** | `lem_claim_removal_branch` (consumer or masker), `lem_claim_removal_branch_dom`, `Masks_region` (readings [220](CORRESPONDENCE-HISTORY.md#reading-220)–[224](CORRESPONDENCE-HISTORY.md#reading-224)) |
| `results/lem-claim-removal` | `lem:claim-removal` | **implemented** | rule level: `claim_removal_data`, `Consumes_exact`, `claim_removal_letregion`, `claim_removal_app`, `Gen_U_intro`, with `Gen_U_step` (reading [221](CORRESPONDENCE-HISTORY.md#reading-221)); the consequences at actual addresses: `lem_claim_removal`, `lem_claim_removal_at` (readings [401](CORRESPONDENCE-HISTORY.md#reading-401)–[402](CORRESPONDENCE-HISTORY.md#reading-402)) |
| `results/lem-claim-site` | `lem:claim-site` | **implemented** | `lem_claim_site` (`⊢data` unused), `lem_claim_site_src` (reading [227](CORRESPONDENCE-HISTORY.md#reading-227)) |
| `results/lem-clause-complete-declared` | `lem:clause-complete-declared` | **implemented** | `CCHyp`, `lem_clause_complete_declared` (general), `lem_clause_complete_declared_exp`, `lem_clause_complete_declared_pat` (the two judgment forms) |
| `results/lem-clause-complete-stable` | `lem:clause-complete-stable` | **implemented** | the twelve transformations, each on the tree it builds from the given one, with its own side conditions: `cc_stable_rename_var`, `cc_stable_rename_atom`, `cc_stable_subst_reg`, `cc_stable_subst_loc`, `cc_stable_subst_val`, `cc_stable_subst_fresh`, `cc_stable_weaken_gs`, `cc_stable_weaken_c`, `cc_stable_weaken_u`, `cc_stable_strengthen_a`, `cc_stable_transport`, `cc_stable_world_weaken`; the tree forms of lem:subst-val and lem:rename-var, `tst`, `TValid_tst`, `ClauseComplete_tst` (milestone [79](CORRESPONDENCE-HISTORY.md#milestone-79), readings [688](CORRESPONDENCE-HISTORY.md#reading-688)–[689](CORRESPONDENCE-HISTORY.md#reading-689)) |
| `results/lem-cone-block` | `lem:cone-block` | **implemented** | `lem_cone_block` (items cb:rule, cb:whole, cb:none; `cone_block_rule`, `cone_W`, `cone_out`; milestone [70](CORRESPONDENCE-HISTORY.md#milestone-70), reading [614](CORRESPONDENCE-HISTORY.md#reading-614)) |
| `results/lem-constructor-claim-below` | `lem:constructor-claim-below` | **implemented** | `lem_constructor_claim_below` (the source's hypotheses through lem:claim-descends; J at its address, its result [M49](CORRESPONDENCE-HISTORY.md#milestone-49)'s chain-walk traversal over the appended store; all three conclusions with resolutions, ends and projections exhibited), `constructor_claim_below_all` (at every witness); `ccb_prelim`, `ccb_partA`, `ccb_down`, `ccb_tail` (readings [437](CORRESPONDENCE-HISTORY.md#reading-437)–[446](CORRESPONDENCE-HISTORY.md#reading-446)) |
| `results/lem-constructor-frontier-clear` | `lem:constructor-frontier-clear` | **implemented** | at every path of the destination's type, the result cursor's projection exhibited and every original-store written index below it, with the `MaxIdx` form (−1 at unwritten positions): `lem_constructor_frontier_clear`, `cfc_bound`, `cfc_maxidx` (reading [522](CORRESPONDENCE-HISTORY.md#reading-522)) |
| `results/lem-constructor-nursery-clear` | `lem:constructor-nursery-clear` | **implemented** | `lem_constructor_nursery_clear`; `constructor_removes_family` (reading [297](CORRESPONDENCE-HISTORY.md#reading-297)) |
| `results/lem-constructor-restores` | `lem:constructor-restores` | **implemented** | at a T-DataConstructor node of a claim-descends derivation, the four output-family items at every path, witnesses before inequalities, the conditional cursor as `FPlus`: `constructor_restores_core`, `lem_constructor_restores`, `constructor_restores_exists`, `constructor_restores_step` (reading [531](CORRESPONDENCE-HISTORY.md#reading-531)) |
| `results/lem-cover-datacon` | `lem:cover-datacon` | **implemented** | all three items at `J`'s exact `U'` and `S⁺`, at the source's hypotheses (`R.π[i] ∉ addrs S` derived): `lem_cover_datacon`, `lem_cover_datacon_core`, with the claims-cover clause in both the Rocq and the TeX form (readings [507](CORRESPONDENCE-HISTORY.md#reading-507)–[511](CORRESPONDENCE-HISTORY.md#reading-511)) |
| `results/lem-creal-wellfounded` | `lem:creal-wellfounded` | **implemented** | `lem_creal_wellfounded` (the four items and the rank's definedness; `MWF` explicit, no `⊢data`), `rank_on`, `chainroot_at_entry` |
| `results/lem-ctor-advance-read` | `lem:ctor-advance-read` | **implemented** | at a T-DataConstructor node of an enclosing derivation, at lem:chain-walk's hypotheses, with the consumed member, its tree and read over the original store and the written cell exhibited: `lem_ctor_advance_read` (and `_root`, Lean's form), `car_empty_path` (readings [513](CORRESPONDENCE-HISTORY.md#reading-513)–[514](CORRESPONDENCE-HISTORY.md#reading-514)) |
| `results/lem-ctor-out-consumable` | `lem:ctor-out-consumable` | **implemented** | retention, one key, the claims-walk tree valid over the appended store with the same end, and the bound at every path of the field type against every `F⁺`: `ctor_out_consumable_core`, `lem_ctor_out_consumable_of_path`, `lem_ctor_out_consumable` (the TeX's hypotheses exactly), `coc_path`, `coc_no_read`, `coc_parent_pending` (reading [530](CORRESPONDENCE-HISTORY.md#reading-530)) |
| `results/lem-ctor-out-entry` | `lem:ctor-out-entry` | **implemented** | at every path, the projection and its resolution, the traversal-or-unwritten disjunction with a positive witness, `F⁺` as the relation `FPlus` (exclusive, functional, existent, equal to `Front` at the appended store), `F⁺_ε = f`: `ctor_out_entry_core`, `lem_ctor_out_entry`, `ctor_out_entry_exists`, `ctor_out_entry_step` (reading [529](CORRESPONDENCE-HISTORY.md#reading-529)) |
| `results/lem-ctor-out-pending` | `lem:ctor-out-pending` | **implemented** | from the rule alone, store-free, at its own Θ and at a node read at the root's Θ; items 2 and 3 separate: `ctor_out_pending_rule`, `lem_ctor_out_pending`, `ctor_out_pending_all` (reading [527](CORRESPONDENCE-HISTORY.md#reading-527)) |
| `results/lem-cursor-proj` | `lem:cursor-proj` | **implemented** | `lem_cursor_proj` |
| `results/lem-deep-extent` | `lem:deep-extent` | **implemented** | `lem_deep_extent` (the four items), `deep_core` (every index of the interval read) (reading [316](CORRESPONDENCE-HISTORY.md#reading-316)) |
| `results/lem-descent` | `lem:descent` | **implemented** | `lem_descent` (at `ctx_addr E`), `descent_focus`, `descent_transport` |
| `results/lem-disjoint-descends` | `lem:disjoint-descends` | **implemented** | `disjoint_descends` (every node occurrence, both items, without `WfDecl`), `lem_disjoint_descends`, `lem_disjoint_descends_pat` (source hypotheses) (reading [120](CORRESPONDENCE-HISTORY.md#reading-120)) |
| `results/lem-disjoint` | `lem:disjoint` | **implemented** | `lem_disjoint` (swf:complete, swf:nursery, distinct key atoms of `M`), `lem_disjoint_src` (with the source's write-once hypothesis, unused) (reading [121](CORRESPONDENCE-HISTORY.md#reading-121)) |
| `results/lem-entry-follows` | `lem:entry-follows` | **implemented** | `lem_entry_follows` (the source's hypotheses), `lem_entry_follows_core`, `Gen_A_step`, `EntryStep`, `StepFacts` (readings [299](CORRESPONDENCE-HISTORY.md#reading-299)–[301](CORRESPONDENCE-HISTORY.md#reading-301)) |
| `results/lem-entry-front-identity` | `lem:entry-front-identity` | **implemented** | `lem_entry_front_identity` (a frontier witness constructed; at every witness, equal defined projections at every non-empty path), `entry_front_cases` (both source cases), `entry_front_root` (the root separately) (readings [433](CORRESPONDENCE-HISTORY.md#reading-433)–[434](CORRESPONDENCE-HISTORY.md#reading-434)) |
| `results/lem-entry-provenance` | `lem:entry-provenance` | **implemented** | `lem_entry_provenance` (a witnessing sequence exists, and **every** one, `WitSeq`: each replacement's producing rule at an exhibited address with `b ⪯ In(p) ⪯ b'`, is classified by its last replacement, `ProvClass`: `ProvSame`, `ProvLetloc`, `ProvCtor` with the own-position equation and, at a strict prefix, `CtorDeep`; pairwise exclusive per sequence, `prov_exclusive`), `prov_seq`, `witseq_of_steps` (milestone [78](CORRESPONDENCE-HISTORY.md#milestone-78), readings [673](CORRESPONDENCE-HISTORY.md#reading-673)–[676](CORRESPONDENCE-HISTORY.md#reading-676)) |
| `results/lem-entry-unwritten` | `lem:entry-unwritten` | **implemented** | `lem_entry_unwritten` (the swf:nursery clause alone, the observation, membership; the cursor, its root index `root_at c [] = Some i` and `R.π[i] ∉ addrs S`); the observation is unused (`entry_unwritten_core`), reading [663](CORRESPONDENCE-HISTORY.md#reading-663) |
| `results/lem-env-in-config` | `lem:env-in-config` | **implemented** | `lem_env_in_config`, `env_fresh_six` (all six environments), `lem_env_in_config_avoids` (objects all of whose atoms and regions are fresh) (reading [403](CORRESPONDENCE-HISTORY.md#reading-403)) |
| `results/lem-family-frontier` | `lem:family-frontier` | **implemented** | `lem_family_frontier_tags`, `lem_family_frontier_after` (at every frontier witness), from `family_frontier_core` (parts A–E, constructive; the advance bound a hypothesis); `front_boundary_pending`, `front_boundary_consumable` (readings [456](CORRESPONDENCE-HISTORY.md#reading-456)–[458](CORRESPONDENCE-HISTORY.md#reading-458)) |
| `results/lem-family-retired` | `lem:family-retired` | **implemented** | `lem_family_retired` (reading [172](CORRESPONDENCE-HISTORY.md#reading-172)) |
| `results/lem-field-projection` | `lem:field-projection` | **implemented** | `lem_field_projection`, `proj_preserved`, `MRes_child` (reading [303](CORRESPONDENCE-HISTORY.md#reading-303)) |
| `results/lem-front-witness` | `lem:front-witness` | **implemented** | `lem_front_witness` (the source's hypotheses), `front_witness_exact`, `front_witness_cfg`; frontier witnesses `front_at_entry_core`; conditional forms under the existential member-front `front_witness_some`, `front_witness_some_nursery` (readings [281](CORRESPONDENCE-HISTORY.md#reading-281)–[284](CORRESPONDENCE-HISTORY.md#reading-284)) |
| `results/lem-function-result-root-pending` | `lem:function-result-root-pending` | **implemented** | `lem_function_result_root_pending`, `function_result_root_pending`, `after_root_of_out`, `wit_of_violation`, `root_wit` (readings [180](CORRESPONDENCE-HISTORY.md#reading-180)–[183](CORRESPONDENCE-HISTORY.md#reading-183)) |
| `results/lem-future-claim-branch` | `lem:future-claim-branch` | **implemented** | `lem_future_claim_branch` (LetPath descent, the selected branch, the factored-field consumer in lem:claim-site's exact form, the observation and chain-root witnesses: `FactoredFieldConsumer`) (readings [484](CORRESPONDENCE-HISTORY.md#reading-484)–[486](CORRESPONDENCE-HISTORY.md#reading-486)) |
| `results/lem-future-claim` | `lem:future-claim` | **implemented** | `lem_future_claim` (a branch through In(R_f), LetPath kept); the rooted API `lem_future_claim_rooted` at `PresHyps` (no CfgWF; not the After package) (readings [485](CORRESPONDENCE-HISTORY.md#reading-485)–[486](CORRESPONDENCE-HISTORY.md#reading-486)) |
| `results/lem-inert-restore` | `lem:inert-restore` | **implemented** | `lem_inert_restore`, `inert_restore_storewf` (reading [359](CORRESPONDENCE-HISTORY.md#reading-359)) |
| `results/lem-initial-cfgwf` | `lem:initial-cfgwf` | **implemented** | `lem_initial_cfgwf_at` (at the admission witness's own main premise), `lem_initial_cfgwf`, `initial_wlog`, `lem_initial_cfgwf_admitted` |
| `results/lem-inversion` | `lem:inversion` | **implemented** | `lem_inversion_rule`, `tinv_*`, `tinv_outputs_*` |
| `results/lem-letloc-rename` | `lem:letloc-rename` | **implemented** | `lem_letloc_rename` (the four rules; the continuation as each rule states it, `letloc_cont`; freshness against `W`, `M` and the declarations and containment at the continuation's inputs; lem:rename-atom's hypotheses derived; the built tree valid, clause-complete, renamed, node for node at each node's Θ, `LetlocRenamed`), `lem_letloc_rename_lexical`, `grounded_cont`, `lem_letloc_rename_fill`, `lem_letloc_rename_at` (milestone [79](CORRESPONDENCE-HISTORY.md#milestone-79), reading [687](CORRESPONDENCE-HISTORY.md#reading-687)) |
| `results/lem-live-prefix` | `lem:live-prefix` | **implemented** | `lem_live_prefix` (the source's hypotheses), `live_prefix_core`, `ChainRoot_seq` (reading [304](CORRESPONDENCE-HISTORY.md#reading-304)) |
| `results/lem-located-coherent` | `lem:located-coherent` | **implemented** | `ResultAgrees`, `lem_located_coherent` |
| `results/lem-logview` | `lem:logview` | **implemented** | the five items at the source's hypothesis: `lem_logview`; `logview_allocated`, `logview_once`, `logview_stamps` (exact range `seq 0 (length S)`), `logview_append` (at a formed append; `snoc_Stamp` for any append), `logview_widen`, `logview_widen_needs` (milestone [80](CORRESPONDENCE-HISTORY.md#milestone-80), reading [692](CORRESPONDENCE-HISTORY.md#reading-692)) |
| `results/lem-max-stamp` | `lem:max-stamp` | **implemented** | `lem_max_stamp` (the source's hypotheses), `max_stamp_core`, `max_violating`, `Violating` (readings [317](CORRESPONDENCE-HISTORY.md#reading-317)–[319](CORRESPONDENCE-HISTORY.md#reading-319)) |
| `results/lem-mustagree-rename` | `lem:mustagree-rename` | **implemented** | both items: `lem_mustagree_rename`, `lem_mustagree_rename_pat`; item 1 `lem_mustagree_rename_atom` (+ `_pat`) (reading [103](CORRESPONDENCE-HISTORY.md#reading-103)); item 2 `lem_mustagree_rename_region` (+ `_pat`), with `IsTrace_rg_1`/`_2`, `W_rg`, `W_all_rg`, `FirstRead_rg`, `MustAgree_rg`, `erase_rg`, `own_block_rg` (reading [108](CORRESPONDENCE-HISTORY.md#reading-108)) |
| `results/lem-name-census` | `lem:name-census` | **implemented** | `lem_name_census`, at the source's hypotheses, the scrutinee any value; output censuses stated positively (reading [503](CORRESPONDENCE-HISTORY.md#reading-503)) |
| `results/lem-nonreintro` | `lem:nonreintro` | **implemented** | `lem_nonreintro` (source hypotheses), `nonreintro_core`, `pending_back` (reading [222](CORRESPONDENCE-HISTORY.md#reading-222)) |
| `results/lem-nursery-exit-branch` | `lem:nursery-exit-branch` | **implemented** | `lem_nursery_exit_branch` (the first removal on β, `PostN`, continuity up to it), `nursery_exit_branch_upto`, `Gen_tags_not_out` (reading [481](CORRESPONDENCE-HISTORY.md#reading-481)) |
| `results/lem-nursery-exit` | `lem:nursery-exit` | **implemented** | `lem_nursery_exit` (existence at an actual address and its generator edge; the census over every edge), `RemovesAs`, `Gen_N_exit`, `Flow_pending_leaves` (reading [478](CORRESPONDENCE-HISTORY.md#reading-478)) |
| `results/lem-nursery-write-geometry` | `lem:nursery-write-geometry` | **implemented** | part 1 `lem_nursery_write_geometry_own` (`RuleAddsN`: a premise's input member outside the set the rule threads there, T-Let's continuation reading the first premise's output, or a leaf's output member outside its input; at the rule's own `OwnWrite`, a `letloc` rule, its bound atom); part 2 `lem_nursery_write_geometry` (`p ∈ W(D)` at a clause-complete derivation) and its per-trace form `lem_nursery_write_geometry_all` (`W_all`, any valid derivation); `nwg_out_sub_in` (readings [667](CORRESPONDENCE-HISTORY.md#reading-667)–[669](CORRESPONDENCE-HISTORY.md#reading-669)) |
| `results/lem-nursery` | `lem:nursery` | **implemented** | `nursery_intro`, `nursery_intro_at` (item 1 rule-local, item 2 at the adding node), `nursery_pattern`, `nursery_out` (the output side), `pending_prov` (the whole subderivation), `atom_prov` (reading [119](CORRESPONDENCE-HISTORY.md#reading-119)) |
| `results/lem-output-atoms` | `lem:output-atoms` | **implemented** | `lem_output_atoms`, `lem_output_atoms_pat`; `tree_atoms`, `result_atoms`, `rule_atoms`, `support_atoms` (reading [99](CORRESPONDENCE-HISTORY.md#reading-99)) |
| `results/lem-pair-conditions` | `lem:pair-conditions` | **implemented** | item 1: `lem_pair_conditions_census` (the census `pending_census`, reading [171](CORRESPONDENCE-HISTORY.md#reading-171), and its freshness consequence through `lem_env_in_config`); items 2–3 at a T-Let: `lem_pair_conditions_let` (item 3 for every atom occurring in `e₁`, as Lean states it), `lem_pair_conditions_let_callout` (item 3 at an application's output atom); the descent of core:bound/core:callout `core_conditions_let` (milestone [73](CORRESPONDENCE-HISTORY.md#milestone-73), readings [631](CORRESPONDENCE-HISTORY.md#reading-631)–[632](CORRESPONDENCE-HISTORY.md#reading-632)) |
| `results/lem-parent-node-clear` | `lem:parent-node-clear` | **implemented** | at a T-DataConstructor node of a claim-descends derivation, for every actual node occurrence of the member's tree over the original store whose root cell stands at the destination's position: `lem_parent_node_clear`, `pnc_bound` (readings [519](CORRESPONDENCE-HISTORY.md#reading-519)–[520](CORRESPONDENCE-HISTORY.md#reading-520)) |
| `results/lem-parta-shapes` | `lem:parta-shapes` | **implemented** | `lem_parta_shapes` (reading [320](CORRESPONDENCE-HISTORY.md#reading-320)) |
| `results/lem-parta` | `lem:parta` | **implemented** | `lem_parta`, `parta_cfg` (readings [322](CORRESPONDENCE-HISTORY.md#reading-322)–[323](CORRESPONDENCE-HISTORY.md#reading-323)) |
| `results/lem-pending-paths` | `lem:pending-paths` | **implemented** | `lem_pending_paths`, `AtPath` (readings [377](CORRESPONDENCE-HISTORY.md#reading-377), [393](CORRESPONDENCE-HISTORY.md#reading-393)) |
| `results/lem-phi-monotone` | `lem:phi-monotone` | **implemented** | `phi_monotone_out`, `phi_monotone_in`, `lem_phi_monotone` |
| `results/lem-pinned` | `lem:pinned` | **implemented** | `lem_pinned`, `letloc_fresh_node` (reading [118](CORRESPONDENCE-HISTORY.md#reading-118)) |
| `results/lem-preservation-ap` | `lem:preservation-ap` | **implemented** | at a general rooted `D_step`, `Q` possibly nonempty, at the source's hypotheses (`APHyps`) and an actual D-App step: `lem_preservation_ap`, `lem_preservation_ap_package` (readings [366](CORRESPONDENCE-HISTORY.md#reading-366)–[374](CORRESPONDENCE-HISTORY.md#reading-374)); the configuration's package as its `Q = ∅` instance (`cfg_ap_hyps`, `dapp_package_cfg_of_ap`); the stages (readings [174](CORRESPONDENCE-HISTORY.md#reading-174)–[352](CORRESPONDENCE-HISTORY.md#reading-352)) as listed in milestones [17](CORRESPONDENCE-HISTORY.md#milestone-17)–[40](CORRESPONDENCE-HISTORY.md#milestone-40). Context reconstruction (lem:preservation-core) and the other contractions are separate |
| `results/lem-preservation-ca` | `lem:preservation-ca` | **implemented** | at a general rooted `D_step`, `Q` possibly nonempty, at the source's hypotheses (`PresHyps`) and the actual D-Case step with its selected clause, fresh atoms, cursors and starting traversals, for the exact `osub` reduct under the whole expression's context: `lem_preservation_ca`, `lem_preservation_ca_package`, `ca_focus` (readings [498](CORRESPONDENCE-HISTORY.md#reading-498)–[506](CORRESPONDENCE-HISTORY.md#reading-506)); the configuration instance `ca_package_cfg` |
| `results/lem-preservation-compose` | `lem:preservation-compose` | **implemented** | `lem_preservation_compose` (from `CfgWF` and the actual `Steps` only), by induction on `rtc` through `steps_preservation`, each intermediate configuration's well-formedness derived by `thm_preservation`; `steps_all_wf` (milestone [74](CORRESPONDENCE-HISTORY.md#milestone-74), reading [645](CORRESPONDENCE-HISTORY.md#reading-645)) |
| `results/lem-preservation-core` | `lem:preservation-core` | **implemented** | the corrected statement (milestone [73](CORRESPONDENCE-HISTORY.md#milestone-73) added that `D_root` derives the whole expression `E_out[e]`, matching the case lemmas' contracts; Lean proves the more general contract without that linkage) — `lem_preservation_core` at the source's hypotheses (general rooted `PresHyps`, `FunWorld`, the bootstrap binding, core:bound, core:callout, the fresh-target condition, the actual contraction at the whole expression's context), with the whole expression's `Step`; existential `lem_preservation_core_package`, focused `lem_preservation_core_focus`; the induction `core_ctx` on the context's depth, the dispatcher `core_hole` over the nine case theorems, the let layer through `le_inner_hyps`, `core_conditions_let` and `lem_preservation_le` (milestone [73](CORRESPONDENCE-HISTORY.md#milestone-73), readings [629](CORRESPONDENCE-HISTORY.md#reading-629)–[638](CORRESPONDENCE-HISTORY.md#reading-638)). Configuration preservation (thm:preservation) and composition (lem:preservation-compose) are their own rows (milestone [74](CORRESPONDENCE-HISTORY.md#milestone-74)) |
| `results/lem-preservation-dc` | `lem:preservation-dc` | **implemented** | at a general rooted `D_step` and the actual D-DataConstructor step (any `Γ`, any `Q`, no configuration): the complete reduct package at the step's own data and returned location (`lem_preservation_dc`, `lem_preservation_dc_package`), the focused form (`dc_focus`) and the configuration corollary (`dc_package_cfg`); StoreWF at the post-state assembled (`dc_storewf`, `dc_post_storewf`) (milestones [57](CORRESPONDENCE-HISTORY.md#milestone-57)–[64](CORRESPONDENCE-HISTORY.md#milestone-64), readings [507](CORRESPONDENCE-HISTORY.md#reading-507)–[566](CORRESPONDENCE-HISTORY.md#reading-566)) |
| `results/lem-preservation-la` | `lem:preservation-la` | **implemented** | at a general rooted `D_step`, `Q` possibly nonempty, at the source's hypotheses (`PresHyps`, the two target conditions) and the actual D-LetLoc-After step with its own cursor, traversal and end, for the exact lexical reduct, the written-index bounds derived (`la_root_bounds`, `la_dagger_root`, `la_dagger_deep`): `lem_preservation_la`, `lem_preservation_la_package`, `la_focus` (readings [489](CORRESPONDENCE-HISTORY.md#reading-489)–[497](CORRESPONDENCE-HISTORY.md#reading-497)); the configuration instance `la_package_cfg`, its target conditions derived |
| `results/lem-preservation-le` | `lem:preservation-le` | **implemented** | the corrected conditional statement (milestone [72](CORRESPONDENCE-HISTORY.md#milestone-72) added the inner input's sort as an explicit hypothesis) — `lem_preservation_le` (milestone [72](CORRESPONDENCE-HISTORY.md#milestone-72), readings [622](CORRESPONDENCE-HISTORY.md#reading-622)–[628](CORRESPONDENCE-HISTORY.md#reading-628)): from the general rooted hypotheses at the T-Let, the actual step (`StepMeta`), the linked inner package at the restricted first premise ([M65](CORRESPONDENCE-HISTORY.md#milestone-65)'s `Q′`), its input sort (now in the statement), the reduct linkage `e₁'' = fill E′ r''` and the called declaration's typing, the complete outer reduct package (`le_package`, `le_package_ex`, `le_package_focus`) with its sorts and clause-completeness. Built from the removal ([M65](CORRESPONDENCE-HISTORY.md#milestone-65), 567–574), the carried continuation ([M66](CORRESPONDENCE-HISTORY.md#milestone-66)–[M69](CORRESPONDENCE-HISTORY.md#milestone-69), 575–607), restoration and transport ([M70](CORRESPONDENCE-HISTORY.md#milestone-70), 608–615), the rebuilt T-Let ([M71](CORRESPONDENCE-HISTORY.md#milestone-71), 616–621) and the outer clauses ([M72](CORRESPONDENCE-HISTORY.md#milestone-72), 622–627). Context preservation (lem:preservation-core, supplying the inner package, core:bound and core:callout; milestone [73](CORRESPONDENCE-HISTORY.md#milestone-73)), composition and configuration preservation (milestone [74](CORRESPONDENCE-HISTORY.md#milestone-74)) are their own rows |
| `results/lem-preservation-lf` | `lem:preservation-lf` | **implemented** | at a general rooted `D_step`, `Q` possibly nonempty, at the source's hypotheses (`PresHyps`, the two target conditions) and the actual D-LetLoc-Advance-Field step with its own cursor `c = M(L'^ρ)`, projection `c_K`, traversal to `g` and replacement, for the exact lexical reduct: `lem_preservation_lf`, `lem_preservation_lf_package`, `lf_focus` (readings [469](CORRESPONDENCE-HISTORY.md#reading-469)–[477](CORRESPONDENCE-HISTORY.md#reading-477)); the configuration instance `lf_package_cfg`, its target conditions derived |
| `results/lem-preservation-lr` | `lem:preservation-lr` | **implemented** | at a general rooted `D_step`, `Q` possibly nonempty, at the source's hypotheses (`PresHyps`) and the actual D-LetRegion step, for the exact lexical reduct, both occurrence branches: `lem_preservation_lr`, `lem_preservation_lr_package` (readings [405](CORRESPONDENCE-HISTORY.md#reading-405)–[413](CORRESPONDENCE-HISTORY.md#reading-413)); the configuration instance `lr_package_cfg` |
| `results/lem-preservation-ls` | `lem:preservation-ls` | **implemented** | at a general rooted `D_step`, `Q` possibly nonempty, at the source's hypotheses (`PresHyps`, the two target conditions) and the actual D-LetLoc-Start step with its own zero cursor, for the exact lexical reduct: `lem_preservation_ls`, `lem_preservation_ls_package` (readings [414](CORRESPONDENCE-HISTORY.md#reading-414)–[421](CORRESPONDENCE-HISTORY.md#reading-421)); the configuration instance `ls_package_cfg`, its target conditions derived |
| `results/lem-preservation-lt` | `lem:preservation-lt` | **implemented** | at a general rooted `D_step`, `Q` possibly nonempty, at the source's hypotheses (`PresHyps`, the two target conditions) and the actual D-LetLoc-Advance-Tags step with its own cursor `c = M(L'^ρ)`, for the exact lexical reduct, the root-level advance bounds derived (`lt_root_bounds`): `lem_preservation_lt`, `lem_preservation_lt_package`, `lt_focus` (readings [460](CORRESPONDENCE-HISTORY.md#reading-460)–[468](CORRESPONDENCE-HISTORY.md#reading-468)); the configuration instance `lt_package_cfg`, its target conditions derived |
| `results/lem-preservation-lv` | `lem:preservation-lv` | **implemented** | at a general rooted `D_step`, `Q` possibly nonempty, at the source's hypotheses (`PresHyps`) and the actual D-Let-Val step, for the exact `osub` reduct: `lem_preservation_lv`, `lem_preservation_lv_package` (readings [375](CORRESPONDENCE-HISTORY.md#reading-375)–[383](CORRESPONDENCE-HISTORY.md#reading-383)); the configuration instance `lv_package_cfg`. The document states the lemma, and lem:preservation-core, at `Γ = ∅`, where no binder clashes and the plain replacement is the step's one result. `lem_preservation_lv` and `lem_preservation_core` are auxiliary contracts at any `Γ` (`ph_locs`, vacuous at `Γ = ∅`) for the canonical contractum `osub`; they imply the document's, `osub` being that result where nothing clashes (`osub_result`, `vresult_nocapture_exact`). At a variable clash, possible only at a non-empty `Γ`, `osub` is typed (`dletval_bridge`, `lem_subst_val_any`) and the other results are not (reading [762](CORRESPONDENCE-HISTORY.md#reading-762)) |
| `results/lem-progress-core` | `lem:progress-core` | **implemented** | `lem_progress_core`, `progress_gen`, proved for the encoded `Step`, whose rules implement the document's dynamic rules as the author settled them (reading [98](CORRESPONDENCE-HISTORY.md#reading-98); milestone [91](CORRESPONDENCE-HISTORY.md#milestone-91), readings [753](CORRESPONDENCE-HISTORY.md#reading-753)–[761](CORRESPONDENCE-HISTORY.md#reading-761)) |
| `results/lem-read-address` | `lem:read-address` | **implemented** | `lem_read_address`, `UseAt_pos`, `ReadAt_reads` (reading [315](CORRESPONDENCE-HISTORY.md#reading-315)) |
| `results/lem-read-wants-nursery` | `lem:read-wants-nursery` | **implemented** | `lem_read_wants_nursery` (node level, the rule's own premises), `read_wants_nursery_at` (by address); the census `a_lookup`, `a_lookup_holds`, `a_lookup_defined`, `a_lookup_rule`; `rwn_after` (the witness is not the entry), `rwn_entry_pending`, `rwn_data`, `rwn_start` (milestone [81](CORRESPONDENCE-HISTORY.md#milestone-81), reading [700](CORRESPONDENCE-HISTORY.md#reading-700)) |
| `results/lem-ready-nursery` | `lem:ready-nursery` | **implemented** | at lem:ready-survivor's hypotheses and swf:entry-max, input membership from the rule's exact pending update, the resolution exhibited, and the universal form: `lem_ready_nursery`, `lem_ready_nursery_core`, `lem_ready_nursery_root` (reading [516](CORRESPONDENCE-HISTORY.md#reading-516)) |
| `results/lem-ready-survivor-family` | `lem:ready-survivor-family` | **implemented** | at a retained consumable at a non-empty descendant path: one key, its resolution, tree and end over the original store exhibited, the root bound, and the bound at the paths its traversal reads (the read-path condition kept): `lem_ready_survivor_family`, `ready_survivor_family_all` (reading [528](CORRESPONDENCE-HISTORY.md#reading-528)) |
| `results/lem-ready-survivor` | `lem:ready-survivor` | **implemented** | at the source's selected clauses (not full StoreWF), at a node of an enclosing derivation, both cursors exhibited, the end read over the original store, and the universal form: `lem_ready_survivor`, `lem_ready_survivor_core`, `lem_ready_survivor_root` (reading [515](CORRESPONDENCE-HISTORY.md#reading-515)) |
| `results/lem-rename-atom` | `lem:rename-atom` | **implemented** | `lem_rename_atom` (source hypotheses; lexical and textual subject), `lem_rename_atom_textual`, `rename_atom_pat`; `TValid_am`, `tree_fresh`, `repl_inj_support`, `node_cenv_exact`, `repl_swp_tree` (readings [101](CORRESPONDENCE-HISTORY.md#reading-101)–[102](CORRESPONDENCE-HISTORY.md#reading-102)) |
| `results/lem-rename-var` | `lem:rename-var` | **implemented** | `lem_rename_var` (source hypotheses; `x' ∉ dom Γ` stated, unused); `typed_ts`, `ts_var_rename`; counterexample `ex_rename_var_counterexample` (reading [110](CORRESPONDENCE-HISTORY.md#reading-110)) |
| `results/lem-restriction-compose` | `lem:restriction-compose` | **implemented** | `lem_restriction_compose` (reading [358](CORRESPONDENCE-HISTORY.md#reading-358)) |
| `results/lem-restriction-premise` | `lem:restriction-premise` | **implemented** | `lem_restriction_premise` (reading [358](CORRESPONDENCE-HISTORY.md#reading-358)) |
| `results/lem-result-loc` | `lem:result-loc` | **implemented** | `result_dest` (alternative 1 always; disjointness and `WfDecl` unused), `lem_result_loc` (source hypotheses and disjunction) (reading [122](CORRESPONDENCE-HISTORY.md#reading-122)) |
| `results/lem-root-atom-unbound` | `lem:root-atom-unbound` | **implemented** | `lem_root_atom_unbound` (the source's hypotheses), `rootN_free`, `rootU_free`, `rootC_free`, `free_pending_root`, `free_not_reenter`; binder scope `scope_own`, `letloc_unique` (readings [288](CORRESPONDENCE-HISTORY.md#reading-288)–[292](CORRESPONDENCE-HISTORY.md#reading-292)) |
| `results/lem-root-clear` | `lem:root-clear` | **implemented** | for `p > 0`, at the chain-walk result over the appended store, every original-store written index at the destination's position below its root, and `i < f(ε)`: `lem_root_clear`, `rcl_bound` (reading [521](CORRESPONDENCE-HISTORY.md#reading-521)) |
| `results/lem-sigma-split` | `lem:sigma-split` | **implemented** | `lem_sigma_split_all`: ss:wf, ss:inj (`lem_sigma_split`, readings [151](CORRESPONDENCE-HISTORY.md#reading-151)–[159](CORRESPONDENCE-HISTORY.md#reading-159)), ss:carry conditional as stated (`lem_sigma_split_carry`, reading [177](CORRESPONDENCE-HISTORY.md#reading-177)); constructing `D₂` belongs to its application (reading [178](CORRESPONDENCE-HISTORY.md#reading-178)) |
| `results/lem-silent-clause` | `lem:silent-clause` | **implemented** | `lem_silent_clause`, `silent_clause_one`, `trace_silent` |
| `results/lem-step-appends` | `lem:step-appends` | **implemented** | `lem_step_appends` at the production `Step` (no typing or well-formedness); `step_store_cases` (the store unchanged, or D-DataConstructor at `fill E (EData K l vs)` with `S'' = S ⊕ (ρ[i], K)`), `step_store_basic`, `step_store_prefix` (reading [664](CORRESPONDENCE-HISTORY.md#reading-664)) |
| `results/lem-straddle-back` | `lem:straddle-back` | **implemented** | `lem_straddle_back` (expression judgment, `SinglyBoundAgainst`), `lem_straddle_back_pat` (clause judgment, `ScopeDiscPat`), `straddle_back_core` (reading [479](CORRESPONDENCE-HISTORY.md#reading-479)) |
| `results/lem-straddle` | `lem:straddle` | **implemented** | `lem_straddle` (the source's hypotheses, at a T-App instance), `lem_straddle_node`; `straddle_core` (swf:straddler and three T-App clauses), `straddle_by_rule` (T-App's descendant premise alone) (reading [704](CORRESPONDENCE-HISTORY.md#reading-704)) |
| `results/lem-stranded-chain` | `lem:stranded-chain` | **implemented** | `lem_stranded_chain` (the TeX's form, expression judgment), `lem_stranded_chain_core` (clause judgments too); termination by `link_wf` (well-founded constraint-link relation) (reading [483](CORRESPONDENCE-HISTORY.md#reading-483)) |
| `results/lem-stranded` | `lem:stranded` | **implemented** | `lem_stranded` (the TeX's form), `lem_stranded_core` (no ⊢data, any key) (reading [482](CORRESPONDENCE-HISTORY.md#reading-482)) |
| `results/lem-strengthen-a` | `lem:strengthen-a` | **implemented** | `lem_strengthen_a`, `TValid_rs` (reading [355](CORRESPONDENCE-HISTORY.md#reading-355)) |
| `results/lem-strengthen-region` | `lem:strengthen-region` | **implemented** | decidable `Q`, possibly infinite, as the source now states: `lem_strengthen_region_dec`, `lem_strengthen_region_dec_pat` (the masked derivation computed, `sq_tree`); finite `Q`: `lem_strengthen_region_fin`; transport along given masks for any `Q` (`TValid_sq`, `lem_strengthen_region_rel(_pat)`); the masks of an arbitrary predicate exist exactly under weak excluded middle at the environments' regions (`MaskA_exists_iff`, `MaskU_exists_iff`, `mask_needs_wlem`); shape and clause-completeness (`ClauseComplete_sq`) (readings [395](CORRESPONDENCE-HISTORY.md#reading-395)–[399](CORRESPONDENCE-HISTORY.md#reading-399), [759](CORRESPONDENCE-HISTORY.md#reading-759)) |
| `results/lem-subst-fresh` | `lem:subst-fresh` | **implemented** | `lem_subst_fresh` for the encoded `freshen` at D-App's supply, its two-environment generalization needing `dom Θ ⊆ dom Θc`, and `lem_subst_fresh_same_theta` at the source's one environment (reading [127](CORRESPONDENCE-HISTORY.md#reading-127)); node correspondence `lem_subst_fresh_nodes`, `lem_subst_fresh_keyed`; D-App's Freshen stage `dapp_stage1_typed` (readings [125](CORRESPONDENCE-HISTORY.md#reading-125)–[133](CORRESPONDENCE-HISTORY.md#reading-133)) |
| `results/lem-subst-loc` | `lem:subst-loc` | **implemented** | `lem_subst_loc` with the seven conditions (reading [138](CORRESPONDENCE-HISTORY.md#reading-138)); node correspondence `lem_subst_loc_nodes`; the `σ_out` corollary `sigma_out_typed` (readings [134](CORRESPONDENCE-HISTORY.md#reading-134)–[143](CORRESPONDENCE-HISTORY.md#reading-143)) |
| `results/lem-subst-reg` | `lem:subst-reg` | **implemented** | `lem_subst_reg` (source hypotheses), `rename_reg_tree`, extension `subst_reg_pat`; `TValid_rg` (generalized over related targets, `ThetaRel`), `DerivFresh`, `theta_fresh_nodes`, `subst_reg_shape` (reading [106](CORRESPONDENCE-HISTORY.md#reading-106)) |
| `results/lem-subst-val` | `lem:subst-val` | **implemented** | `lem_subst_val` (source hypotheses) on the representative `tsubst`, with `tsubst_CaSubst`/`typed_tsubst_CaSubst` (the `CaSubst` specification), `tsubst_csub_alpha`; `dletval_typed`, `ex_csub_interface` (readings [109](CORRESPONDENCE-HISTORY.md#reading-109)–[112](CORRESPONDENCE-HISTORY.md#reading-112)); the operational bridges on `osub`: `dletval_bridge`, `dcase_bridge` (milestone [17.1](CORRESPONDENCE-HISTORY.md#milestone-17.1), readings [113](CORRESPONDENCE-HISTORY.md#reading-113)–[116](CORRESPONDENCE-HISTORY.md#reading-116)); the simultaneous form on typing trees, `sim_subst` (a finite map by `vsub`, with `SubRel`, `LocsIn`, `VCap`; structure, traces and `MustAgree` kept), readings [190](CORRESPONDENCE-HISTORY.md#reading-190)–[193](CORRESPONDENCE-HISTORY.md#reading-193) |
| `results/lem-trace-last-write` | `lem:trace-last-write` | **implemented** | `lem_trace_last_write`, `lem_trace_last_write_core`, `IsWTrace`, `last_writer` |
| `results/lem-transport` | `lem:transport` | **implemented** | `lem_transport` (the source's five restrictions), `transport_core` (without restriction 2), `transport_core_pat`; output `TOut`, `dom`, sort, uniqueness `transport_out_unique`; correspondence `lem_transport_shape`; `MustAgree_defined`, `AEnvEq_of_obs` (readings [249](CORRESPONDENCE-HISTORY.md#reading-249)–[260](CORRESPONDENCE-HISTORY.md#reading-260)). Its D-App application is implemented at milestone [32](CORRESPONDENCE-HISTORY.md#milestone-32) (`dapp_transport_cfgwf`, readings [263](CORRESPONDENCE-HISTORY.md#reading-263)–[273](CORRESPONDENCE-HISTORY.md#reading-273)) |
| `results/lem-type-safety-general` | `lem:type-safety-general` | **implemented** | `lem_type_safety_general` (from `CfgWF` and the actual `Steps` only: Θ ⊑, `CfgWF` at the same τ, a value or an actual next step with Θ ⊑), `lem_type_safety_general_loc`; for the encoded `Step` (milestone [75](CORRESPONDENCE-HISTORY.md#milestone-75), reading [647](CORRESPONDENCE-HISTORY.md#reading-647)) |
| `results/lem-uenv-flow-facts` | `lem:uenv-flow-facts` | **implemented** | `Gen_acyclic`, `Flow_antisym`, `sibling_incomparable`, `sandwich`, `branch_one_clause`, `comparable_iff_branch` |
| `results/lem-unkeyed-pending` | `lem:unkeyed-pending` | **implemented** | items up:stuck (`unkeyed_stuck`, reading [349](CORRESPONDENCE-HISTORY.md#reading-349)) and up:keyed (`unkeyed_keyed`, reading [360](CORRESPONDENCE-HISTORY.md#reading-360)) |
| `results/lem-unstarted-empty` | `lem:unstarted-empty` | **implemented** | `lem_unstarted_empty` (the source's hypotheses; the write log unused), `unstarted_empty_core` (swf:nursery, swf:claims-walk, `NoResolutionAt` by resolution), `lem_unstarted_empty_unstarted` (the corollary: awf:unstarted, `φ` at every valid path); `no_key_no_resolution`, `outside_theta`, `missing_alloc_key`, `unstarted_observe` (milestone [80](CORRESPONDENCE-HISTORY.md#milestone-80), reading [694](CORRESPONDENCE-HISTORY.md#reading-694)) |
| `results/lem-vwf-decomp` | `lem:vwf-decomp` | **implemented** | `lem_vwf_decomp` (at a derivation; occurrence witness `DecUse`), `lem_vwf_decomp_valid` |
| `results/lem-vwf-forward` | `lem:vwf-forward` | **implemented** | `lem_vwf_forward`, `vwf_curle` |
| `results/lem-vwf-fun` | `lem:vwf-fun` | **implemented** | `lem_vwf_fun_functional`, `lem_vwf_fun_extend` |
| `results/lem-vwf-interval` | `lem:vwf-interval` | **implemented** | `lem_vwf_interval`, `vwf_written` |
| `results/lem-vwf-inv` | `lem:vwf-inv` | **implemented** | `lem_vwf_inv`, `vwf_inv_data`, `node_view` |
| `results/lem-weaken-c` | `lem:weaken-c` | **implemented** | `lem_weaken_c_src`, `lem_weaken_c`, `TValid_wk`, `CRootOK_of_root` (readings [199](CORRESPONDENCE-HISTORY.md#reading-199)–[206](CORRESPONDENCE-HISTORY.md#reading-206)) |
| `results/lem-weaken-gs` | `lem:weaken-gs` | **implemented** | `lem_weaken_gs` (source hypotheses), `lem_weaken_gs_strong` (without the unused side condition), `TValid_wk` (readings [199](CORRESPONDENCE-HISTORY.md#reading-199)–[206](CORRESPONDENCE-HISTORY.md#reading-206)) |
| `results/lem-weaken-u` | `lem:weaken-u` | **implemented** | `lem_weaken_u`, `TValid_wk` (readings [199](CORRESPONDENCE-HISTORY.md#reading-199)–[206](CORRESPONDENCE-HISTORY.md#reading-206)) |
| `results/lem-world-adequacy` | `lem:world-adequacy` | **implemented** | `lem_world_adequacy` (the source's hypotheses, at production `Step`), `world_adequacy_core` (derivation and runtime adequacy `RtAdq` only), `world_adequacy_frame`; all nine contractions at their exact representatives (`world_basic`), Freshen (`ExprAdq_fr`), `σ` (`ExprAdq_ls`, `dapp_LSAdq`), the context (`ExprAdq_refill`) (readings [705](CORRESPONDENCE-HISTORY.md#reading-705)–[707](CORRESPONDENCE-HISTORY.md#reading-707)) |
| `results/lem-world-weaken` | `lem:world-weaken` | **implemented** | every family of the statement: typing trees node by node at each node's extended Θ (`TValid_ww`, `ww_corr`, `theta_at_ww`, `theta_at_valid`; `fun_ww`, `prog_ww`, `Typing_ww`), clause-completeness separately (`ClauseComplete_ww`), adequacy (`Adequate_ww`), formation, resolution, allocated positions, observations, frontiers, allocation and all fourteen store clauses under coverage (`*_cov`, `StoreWF_cov`), the invariant (`WfInv_ww`); the Θ-independent families take no Θ; `lem_world_weaken`, `lem_world_weaken_runtime` (readings [384](CORRESPONDENCE-HISTORY.md#reading-384)–[394](CORRESPONDENCE-HISTORY.md#reading-394)) |
| `results/lem-write-fixed` | `lem:write-fixed` | **implemented** | `lem_write_fixed`, `installed_own`, `local_update` |
| `results/lem-write-once` | `lem:write-once` | **implemented** | `lem_write_once` (the source's hypotheses; ⊢data and the write log unused): A or B, not both; `WriteOnceB` read off the step's own context, redex, `BasicStep` and unique resolution, with the T-DataConstructor node at `ctx_addr E` (`descent_node`, `tinv_data`), its input `AlCtxEq` the root's, `l` in its input `N`, not in its output; `write_once_core` (swf:nursery only), `write_once_excl`, `write_once_store_iff` (milestone [80](CORRESPONDENCE-HISTORY.md#milestone-80), reading [693](CORRESPONDENCE-HISTORY.md#reading-693)) |
| `results/lem-writeonce-datacon` | `lem:writeonce-datacon` | **implemented** | at `J`'s exact `N'`, at the source's hypotheses (the write log unused): `lem_writeonce_datacon`, `lem_writeonce_datacon_core` (readings [507](CORRESPONDENCE-HISTORY.md#reading-507)–[509](CORRESPONDENCE-HISTORY.md#reading-509)) |
| `results/thm-equivariance` | `thm:equivariance` | **implemented** | item 1 (typing), both directions, every judgment form, any Γ, node for node, clause-completeness: `thm_equivariance_typing` (readings [711](CORRESPONDENCE-HISTORY.md#reading-711)–[713](CORRESPONDENCE-HISTORY.md#reading-713)); item 2 (well-formedness), both directions, no hypothesis on function names: `thm_equivariance_cfgwf`, `CfgWF_pm` (readings [715](CORRESPONDENCE-HISTORY.md#reading-715)–[718](CORRESPONDENCE-HISTORY.md#reading-718)); item 3 (steps) at well-formed configurations with the declared names fixed, both directions, the converse at an arbitrary target, runs: `BasicStep_pm`, `step_pm_iff`, `step_pm_bwd`, `steps_pm_iff` (readings [720](CORRESPONDENCE-HISTORY.md#reading-720)–[721](CORRESPONDENCE-HISTORY.md#reading-721)); the type-safety corollary: `type_safety_hyps_pm`, `init_cfg_pm`, `program_theta_pm`, `TypeSafeAt_pm`; bundled `thm_equivariance` (reading [722](CORRESPONDENCE-HISTORY.md#reading-722)) |
| `results/thm-preservation` | `thm:preservation` | **implemented** | `thm_preservation` (from `CfgWF` and the actual `Step` only: Θ ⊑ Θ' and `CfgWF` at the same τ); the witness level `thm_preservation_witnesses` (at any given witness: the new witness, Σ' ⊇ Σρ, C' agreeing with Cρ with at most the contraction's bound key besides, the result location ρ applied, the step metadata unique up to D-Case's pick order, the reduct package); `cfg_core_hyps`, `cfg_target_fresh`, `step_boot_keep`, `step_fun_typing`, `step_meta_lty_ty` (milestone [74](CORRESPONDENCE-HISTORY.md#milestone-74), readings [639](CORRESPONDENCE-HISTORY.md#reading-639)–[646](CORRESPONDENCE-HISTORY.md#reading-646)) |
| `results/thm-progress` | `thm:progress` | **implemented** | `thm_progress`, for the encoded `Step`; conditional as lem:progress-core |
| `results/thm-type-safety` | `thm:type-safety` | **implemented** | `thm_type_safety` (the source's hypotheses on `P` and `b`, the initial configuration `⟨Θ_{P;b}; ε; M_0; e_0⟩` and an actual `Steps`; its well-formedness derived), `thm_type_safety_at`, `type_safety_of_admitted`; for the encoded `Step` (milestone [75](CORRESPONDENCE-HISTORY.md#milestone-75), reading [648](CORRESPONDENCE-HISTORY.md#reading-648)) |
| `prose/ex-after-unwritten` | — | **implemented** | the variant (`au_main_swap`: ex-tree-node's program, the `after` binding and the left subtree's `let` exchanged); no derivation at any declarations, functions, `Θ`, typing context, input and output triple and located type (`au_untypable`, from T-LetLoc-Advance-Tags' pending output against T-LetLoc-After, `au_tags_pending`); no T-Program derivation at any bootstrap data (`au_no_prog_typing`, `au_rejected`, `au_not_admitted`); the completeness and consumability premises fail on their own at T-Program's inputs (`au_untypable_sigma`, `au_untypable_unconsumable`) (milestone [86](CORRESPONDENCE-HISTORY.md#milestone-86), reading [727](CORRESPONDENCE-HISTORY.md#reading-727)) |
| `prose/ex-copy` | — | **implemented** | the program at its own declaration of `Nat` (`DDn`, `Examples/Copy.v`); T-FunctionDef for the recursive `copy`, the call typed by T-App at `Function(copy)` (`cp_fun_typed`), the binder at `R1` (`cp_binder_pos`); `Θ_{P;b} = {R, R0, R1 ↦ Nat}`, the body at `Θ_{P;b}[R2 ↦ Nat]`, outputs masked (`cp_theta`, `cp_letregion_body_theta`); admission (`cp_admitted`); the fifteen transitions `cp_step1` (D-LetRegion, exact reduct `cp_step1_reduct`) … `cp_step15`, `cp_trace_steps`, `cp_run_nsteps`, `cp_run`; only the first step changes `Θ` (`cp_trace_theta`); the D-App supplies and substitutions (`cp_dapp_data`); the final store and both read-backs (`cp_final_store`, `cp_readback`, `cp_input_readback`); type safety at every configuration (`cp_trace_safe`, `cp_safe_initial`, `cp_safe_final`); no termination claim (milestone [86](CORRESPONDENCE-HISTORY.md#milestone-86), reading [728](CORRESPONDENCE-HISTORY.md#reading-728)) |
| `prose/ex-tree-node` | — | **implemented** | the program at the running example's two declarations (`Examples/TreeNode.v`, `tn_main_eq`, `tn_three_forms`); admission at `Θ_{P;b} = {R ↦ Tree}` (`tn_theta`, `tn_admitted`), T-Program's inputs and the constructor's chain (`tn_root_inputs`, `tn_node_chain`); the ten transitions `tn_step1` … `tn_step10`, `tn_trace_steps`, `tn_run_nsteps`, `tn_run`; `Θ` unchanged (`tn_trace_theta`); the final store in write order and the event order (`tn_final_store`, `tn_event_order`); the read-back `Node(MkP, Leaf, Leaf)` from the zero cursor (`tn_readback`); type safety at every configuration (`tn_trace_safe`, `tn_safe_initial`, `tn_safe_final`) (milestone [86](CORRESPONDENCE-HISTORY.md#milestone-86), reading [726](CORRESPONDENCE-HISTORY.md#reading-726)) |
| `prose/rem-creal-advfield` | — | prose |  |
| `prose/rem-wfdecl-renaming` | — | prose |  |
| `prose/sec-vwf-derived-views-intro` | — | **implemented** | the judgment conventions: `io_in_sort`, `io_out_sort` |
| `prose/sem-allocation-state-conventions` | — | prose |  |
| `prose/sem-configurations` | — | prose |  |
| `prose/sem-contextual-reduction` | — | prose |  |
| `prose/sem-metatheory-fixed-context` | — | prose |  |
<!-- coverage:end -->
