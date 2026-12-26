import Juggler.Descent

namespace Juggler.Block257

private theorem checked1 : oddBlock 11 2105345 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2107393 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2109441 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2111489 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2105345 ≤ i) (hi : i < 2113537) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2109441
  ·
    by_cases cut1_2 : i < 2107393
    ·
      exact oddBlockSound 11 2105345 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2107393 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2111489
    ·
      exact oddBlockSound 11 2109441 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2111489 checked4 i (by omega) (by omega)

end Juggler.Block257
