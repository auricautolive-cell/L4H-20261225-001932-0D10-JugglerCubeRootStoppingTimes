import Juggler.Descent

namespace Juggler.Block352

private theorem checked1 : oddBlock 11 2883585 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2885633 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2887681 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2889729 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2883585 ≤ i) (hi : i < 2891777) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2887681
  ·
    by_cases cut1_2 : i < 2885633
    ·
      exact oddBlockSound 11 2883585 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2885633 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2889729
    ·
      exact oddBlockSound 11 2887681 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2889729 checked4 i (by omega) (by omega)

end Juggler.Block352
