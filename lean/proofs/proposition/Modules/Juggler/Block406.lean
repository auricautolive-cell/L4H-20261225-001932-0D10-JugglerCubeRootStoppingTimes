import Juggler.Descent

namespace Juggler.Block406

private theorem checked1 : oddBlock 11 3325953 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3328001 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3330049 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3332097 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3325953 ≤ i) (hi : i < 3334145) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3330049
  ·
    by_cases cut1_2 : i < 3328001
    ·
      exact oddBlockSound 11 3325953 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3328001 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3332097
    ·
      exact oddBlockSound 11 3330049 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3332097 checked4 i (by omega) (by omega)

end Juggler.Block406
