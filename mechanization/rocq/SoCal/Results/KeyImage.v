(** * Laws of the key image

    - [lookup_kimg]: exactly, the image holds [k' ↦ v'] iff some
      non-colliding key [k ↦ v] of the map has [k' = hk k], [v' = hv v];
    - [kimg_inj]: at a key no other key shares an image with, the lookup
      commutes;
    - at a bijection ([Cancel] and [Inj]): no collision, lookup both ways
      ([kimg_bij], [kimg_bij']), insertion and deletion commute;
    - [kimg_agree]: two key maps and two value maps agreeing on the
      map's entries give one image. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import KeyImage.

Section laws.
  Context {K V : Type} `{Countable K}.
  Context (hk : K → K) (hv : V → V).

  Lemma kcollides_spec (m : gmap K V) k :
    kcollides hk m k = true ↔ ∃ k2 v2, m !! k2 = Some v2 ∧ k2 ≠ k ∧ hk k2 = hk k.
  Proof.
    unfold kcollides. rewrite existsb_exists. split.
    - intros (k2 & Hk2 & Hb). apply bool_decide_eq_true in Hb as [Hne Heq].
      apply elem_of_list_In, elem_of_list_fmap in Hk2 as ([k2' v2] & -> & Hkv). apply elem_of_map_to_list in Hkv.
      by exists k2', v2.
    - intros (k2 & v2 & Hk2 & Hne & Heq). exists k2. split; [|by apply bool_decide_eq_true].
      apply elem_of_list_In, elem_of_list_fmap. exists (k2, v2). split; [done|]. by apply elem_of_map_to_list.
  Qed.

  Local Lemma omap_keys_nodup (m : gmap K V) (l : list (K * V)) :
    NoDup l.*1 → (∀ kv, kv ∈ l → m !! kv.1 = Some kv.2) →
    NoDup (omap (λ kv : K * V, if kcollides hk m kv.1 then None else Some (hk kv.1, hv kv.2)) l).*1.
  Proof.
    induction l as [|[k v] l IH]; intros Hnd Hin; simpl; [constructor|].
    apply NoDup_cons in Hnd as [Hk Hnd].
    assert (IH' := IH Hnd ltac:(intros kv Hkv; apply Hin; by right)).
    destruct (kcollides hk m k) eqn:Hc; simpl; [done|]. constructor; [|done].
    intros ([k' v'] & Heq & Hkv)%elem_of_list_fmap. simpl in Heq.
    apply elem_of_list_omap in Hkv as ([k2 v2] & Hkv2 & Hom). simpl in Hom.
    destruct (kcollides hk m k2) eqn:Hc2; [done|]. injection Hom as <- <-.
    assert (Hne : k2 ≠ k) by (intros ->; apply Hk; apply elem_of_list_fmap; by exists (k, v2)).
    pose proof (Hin (k2, v2) ltac:(by right)) as Hl2. simpl in Hl2.
    assert (kcollides hk m k = true) as Hcc; [|by rewrite Hcc in Hc].
    apply kcollides_spec. by exists k2, v2.
  Qed.

  Theorem lookup_kimg (m : gmap K V) k' v' :
    kimg hk hv m !! k' = Some v' ↔ ∃ k v, m !! k = Some v ∧ kcollides hk m k = false ∧ k' = hk k ∧ v' = hv v.
  Proof.
    unfold kimg. rewrite <-elem_of_list_to_map.
    2:{ apply omap_keys_nodup; [apply NoDup_fst_map_to_list|]. intros [k v] Hkv. by apply elem_of_map_to_list. }
    rewrite elem_of_list_omap. split.
    - intros ([k v] & Hkv & Hom). simpl in Hom. destruct (kcollides hk m k) eqn:Hc; [done|].
      injection Hom as <- <-. apply elem_of_map_to_list in Hkv. by exists k, v.
    - intros (k & v & Hk & Hc & -> & ->). exists (k, v). split; [by apply elem_of_map_to_list|]. simpl. by rewrite Hc.
  Qed.

  Lemma lookup_kimg_None (m : gmap K V) k' :
    kimg hk hv m !! k' = None ↔ ∀ k v, m !! k = Some v → kcollides hk m k = false → k' ≠ hk k.
  Proof.
    split.
    - intros Hall k v Hk Hc ->. assert (Hs : kimg hk hv m !! hk k = Some (hv v)) by (apply lookup_kimg; by exists k, v).
      congruence.
    - intros Hall. destruct (kimg hk hv m !! k') as [v'|] eqn:E; [|done].
      apply lookup_kimg in E as (k & v & Hk & Hc & -> & _). by destruct (Hall k v Hk Hc).
  Qed.

  Theorem kimg_inj (m : gmap K V) k :
    (∀ k2, is_Some (m !! k2) → hk k2 = hk k → k2 = k) → kimg hk hv m !! hk k = hv <$> m !! k.
  Proof.
    intros Hk. destruct (m !! k) as [v|] eqn:Hmk; simpl.
    - apply lookup_kimg. exists k, v. split_and!; [done| |done|done].
      destruct (kcollides hk m k) eqn:Hc; [|done]. apply kcollides_spec in Hc as (k2 & v2 & Hk2 & Hne & Heq).
      exfalso. apply Hne. apply Hk; [by eexists|done].
    - destruct (kimg hk hv m !! hk k) as [v'|] eqn:E; [|done].
      apply lookup_kimg in E as (k2 & v2 & Hk2 & _ & Heq & _).
      assert (k2 = k) as -> by (apply Hk; [by eexists|done]). congruence.
  Qed.

  Lemma kcollides_inj (m : gmap K V) k : (∀ k1 k2, hk k1 = hk k2 → k1 = k2) → kcollides hk m k = false.
  Proof.
    intros Hinj. destruct (kcollides hk m k) eqn:Hc; [|done].
    apply kcollides_spec in Hc as (k2 & v2 & _ & Hne & Heq). by apply Hinj in Heq.
  Qed.
End laws.

Section bij.
  Context {K V : Type} `{Countable K}.
  Context {hk hk' : K → K} `{!Cancel (=) hk hk', !Inj (=) (=) hk} (hv : V → V).

  Local Lemma hk_gf k : hk' (hk k) = k.
  Proof. apply (inj hk). apply (cancel hk hk'). Qed.

  Lemma kimg_bij (m : gmap K V) k : kimg hk hv m !! hk k = hv <$> m !! k.
  Proof. apply kimg_inj. intros k2 _ Heq. by apply (inj hk). Qed.

  Lemma kimg_bij' (m : gmap K V) k : kimg hk hv m !! k = hv <$> m !! hk' k.
  Proof. rewrite <-kimg_bij. by rewrite (cancel hk hk'). Qed.

  Lemma kimg_insert (m : gmap K V) k v : kimg hk hv (<[k := v]> m) = <[hk k := hv v]> (kimg hk hv m).
  Proof.
    apply map_eq. intros x. rewrite kimg_bij'. destruct (decide (x = hk k)) as [->|Hne].
    - rewrite hk_gf, !lookup_insert. done.
    - rewrite (lookup_insert_ne (kimg _ _ _)) by done. rewrite lookup_insert_ne; [by rewrite kimg_bij'|].
      intros Heq. apply Hne. by rewrite Heq, (cancel hk hk').
  Qed.

  Lemma kimg_delete (m : gmap K V) k : kimg hk hv (delete k m) = delete (hk k) (kimg hk hv m).
  Proof.
    apply map_eq. intros x. rewrite kimg_bij'. destruct (decide (x = hk k)) as [->|Hne].
    - rewrite hk_gf, !lookup_delete. done.
    - rewrite (lookup_delete_ne (kimg _ _ _)) by done. rewrite lookup_delete_ne; [by rewrite kimg_bij'|].
      intros Heq. apply Hne. by rewrite Heq, (cancel hk hk').
  Qed.

  Lemma kimg_empty : kimg hk hv (∅ : gmap K V) = ∅.
  Proof. apply map_eq. intros x. by rewrite kimg_bij', !lookup_empty. Qed.

  Lemma kimg_singleton k v : kimg hk hv ({[k := v]} : gmap K V) = {[hk k := hv v]}.
  Proof. by rewrite <-!insert_empty, kimg_insert, kimg_empty. Qed.
End bij.

Section agree.
  Context {K V : Type} `{Countable K}.

  Local Lemma omap_agree {A B} (h1 h2 : A → option B) (l : list A) : (∀ x, x ∈ l → h1 x = h2 x) → omap h1 l = omap h2 l.
  Proof.
    intros Hh. apply list_omap_ext. apply Forall2_same_length_lookup. split; [done|].
    intros i x y Hx Hy. rewrite Hx in Hy. injection Hy as <-. apply Hh. by eapply elem_of_list_lookup_2.
  Qed.

  Local Lemma existsb_agree {A} (p q : A → bool) (l : list A) : (∀ x, x ∈ l → p x = q x) → existsb p l = existsb q l.
  Proof.
    induction l as [|x l IH]; intros Hh; simpl; [done|].
    assert (IH' : existsb p l = existsb q l) by (apply IH; intros y Hy; apply Hh; by right).
    rewrite (Hh x ltac:(by left)), IH'. done.
  Qed.

  Lemma kimg_agree (hk1 hk2 : K → K) (hv1 hv2 : V → V) (m : gmap K V) :
    (∀ k v, m !! k = Some v → hk1 k = hk2 k) → (∀ k v, m !! k = Some v → hv1 v = hv2 v) →
    kimg hk1 hv1 m = kimg hk2 hv2 m.
  Proof.
    intros Hk Hv. unfold kimg. f_equal. apply omap_agree. intros [k v] Hkv%elem_of_map_to_list. simpl.
    assert (Hc : kcollides hk1 m k = kcollides hk2 m k).
    { unfold kcollides. apply existsb_agree. intros k2 ([k2' v2] & -> & Hk2)%elem_of_list_fmap.
      apply elem_of_map_to_list in Hk2. simpl. by rewrite (Hk _ _ Hk2), (Hk _ _ Hkv). }
    rewrite Hc. destruct (kcollides hk2 m k); [done|]. by rewrite (Hk _ _ Hkv), (Hv _ _ Hkv).
  Qed.
End agree.
