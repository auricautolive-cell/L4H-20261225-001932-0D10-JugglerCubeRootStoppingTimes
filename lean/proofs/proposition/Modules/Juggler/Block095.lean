import Juggler.Descent

namespace Juggler.Block095

private theorem checked1 : oddBlock 11 778241 = true := by decide +kernel
private theorem checked2 : oddBlock 11 780289 = true := by decide +kernel
private theorem checked3 : oddBlock 11 782337 = true := by decide +kernel
private theorem checked4 : oddBlock 11 784385 = true := by decide +kernel

theorem covered (i : Nat) (lo : 778241 ≤ i) (hi : i < 786433) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 782337
  ·
    by_cases cut1_2 : i < 780289
    ·
      exact oddBlockSound 11 778241 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 780289 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 784385
    ·
      exact oddBlockSound 11 782337 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 784385 checked4 i (by omega) (by omega)

end Juggler.Block095
