import Juggler.Descent

namespace Juggler.Block100

private theorem checked1 : oddBlock 11 819201 = true := by decide +kernel
private theorem checked2 : oddBlock 11 821249 = true := by decide +kernel
private theorem checked3 : oddBlock 11 823297 = true := by decide +kernel
private theorem checked4 : oddBlock 11 825345 = true := by decide +kernel

theorem covered (i : Nat) (lo : 819201 ≤ i) (hi : i < 827393) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 823297
  ·
    by_cases cut1_2 : i < 821249
    ·
      exact oddBlockSound 11 819201 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 821249 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 825345
    ·
      exact oddBlockSound 11 823297 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 825345 checked4 i (by omega) (by omega)

end Juggler.Block100
