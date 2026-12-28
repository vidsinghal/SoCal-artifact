(** * The image of a finite map under a key map, collisions explicit

    [kimg hk hv m] relabels every key of [m] by [hk] and every value by
    [hv]. Two distinct keys with one image collide, and then neither is
    kept ([kcollides]): the image is defined exactly at the keys with a
    unique preimage. The image does not depend on a construction order
    ([SoCal.Results.KeyImage.lookup_kimg]). Region renaming uses it for
    allocation environments (region keys), constraint environments
    (located keys), and, at a bijection, region typing environments. *)

From stdpp Require Import prelude gmap.

Section kimg.
  Context {K V : Type} `{Countable K}.
  Context (hk : K → K) (hv : V → V).

  (** A key of [m] collides when another key of [m] has its image. *)
  Definition kcollides (m : gmap K V) (k : K) : bool :=
    existsb (λ k2, bool_decide (k2 ≠ k ∧ hk k2 = hk k)) (map_to_list m).*1.

  Definition kimg (m : gmap K V) : gmap K V :=
    list_to_map (omap (λ kv : K * V, if kcollides m kv.1 then None else Some (hk kv.1, hv kv.2)) (map_to_list m)).
End kimg.
