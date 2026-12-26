import Juggler.Descent

namespace Juggler.Block417

private theorem checked1 : oddBlock 11 3416065 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3418113 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3420161 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3422209 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3416065 ≤ i) (hi : i < 3424257) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3420161
  ·
    by_cases cut1_2 : i < 3418113
    ·
      exact oddBlockSound 11 3416065 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3418113 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3422209
    ·
      exact oddBlockSound 11 3420161 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3422209 checked4 i (by omega) (by omega)

end Juggler.Block417
