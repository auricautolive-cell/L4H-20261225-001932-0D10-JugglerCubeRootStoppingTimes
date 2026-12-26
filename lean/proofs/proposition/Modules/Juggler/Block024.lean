import Juggler.Descent

namespace Juggler.Block024

private theorem checked1 : oddBlock 11 196609 = true := by decide +kernel
private theorem checked2 : oddBlock 11 198657 = true := by decide +kernel
private theorem checked3 : oddBlock 11 200705 = true := by decide +kernel
private theorem checked4 : oddBlock 11 202753 = true := by decide +kernel

theorem covered (i : Nat) (lo : 196609 ≤ i) (hi : i < 204801) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 200705
  ·
    by_cases cut1_2 : i < 198657
    ·
      exact oddBlockSound 11 196609 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 198657 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 202753
    ·
      exact oddBlockSound 11 200705 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 202753 checked4 i (by omega) (by omega)

end Juggler.Block024
