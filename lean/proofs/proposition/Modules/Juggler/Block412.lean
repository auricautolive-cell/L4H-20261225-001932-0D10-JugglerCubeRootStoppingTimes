import Juggler.Descent

namespace Juggler.Block412

private theorem checked1 : oddBlock 11 3375105 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3377153 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3379201 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3381249 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3375105 ≤ i) (hi : i < 3383297) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3379201
  ·
    by_cases cut1_2 : i < 3377153
    ·
      exact oddBlockSound 11 3375105 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3377153 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3381249
    ·
      exact oddBlockSound 11 3379201 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3381249 checked4 i (by omega) (by omega)

end Juggler.Block412
