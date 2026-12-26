import Juggler.Descent

namespace Juggler.Block316

private theorem checked1 : oddBlock 11 2588673 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2590721 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2592769 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2594817 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2588673 ≤ i) (hi : i < 2596865) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2592769
  ·
    by_cases cut1_2 : i < 2590721
    ·
      exact oddBlockSound 11 2588673 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2590721 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2594817
    ·
      exact oddBlockSound 11 2592769 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2594817 checked4 i (by omega) (by omega)

end Juggler.Block316
