import Juggler.Descent

namespace Juggler.Block279

private theorem checked1 : oddBlock 11 2285569 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2287617 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2289665 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2291713 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2285569 ≤ i) (hi : i < 2293761) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2289665
  ·
    by_cases cut1_2 : i < 2287617
    ·
      exact oddBlockSound 11 2285569 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2287617 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2291713
    ·
      exact oddBlockSound 11 2289665 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2291713 checked4 i (by omega) (by omega)

end Juggler.Block279
