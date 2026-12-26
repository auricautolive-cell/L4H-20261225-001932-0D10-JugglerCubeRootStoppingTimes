import Juggler.Descent

namespace Juggler.Block303

private theorem checked1 : oddBlock 11 2482177 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2484225 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2486273 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2488321 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2482177 ≤ i) (hi : i < 2490369) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2486273
  ·
    by_cases cut1_2 : i < 2484225
    ·
      exact oddBlockSound 11 2482177 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2484225 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2488321
    ·
      exact oddBlockSound 11 2486273 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2488321 checked4 i (by omega) (by omega)

end Juggler.Block303
