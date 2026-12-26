import Juggler.Descent

namespace Juggler.Block322

private theorem checked1 : oddBlock 11 2637825 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2639873 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2641921 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2643969 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2637825 ≤ i) (hi : i < 2646017) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2641921
  ·
    by_cases cut1_2 : i < 2639873
    ·
      exact oddBlockSound 11 2637825 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2639873 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2643969
    ·
      exact oddBlockSound 11 2641921 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2643969 checked4 i (by omega) (by omega)

end Juggler.Block322
