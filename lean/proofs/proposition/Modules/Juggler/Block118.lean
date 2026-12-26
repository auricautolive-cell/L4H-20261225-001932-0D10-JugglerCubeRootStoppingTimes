import Juggler.Descent

namespace Juggler.Block118

private theorem checked1 : oddBlock 11 966657 = true := by decide +kernel
private theorem checked2 : oddBlock 11 968705 = true := by decide +kernel
private theorem checked3 : oddBlock 11 970753 = true := by decide +kernel
private theorem checked4 : oddBlock 11 972801 = true := by decide +kernel

theorem covered (i : Nat) (lo : 966657 ≤ i) (hi : i < 974849) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 970753
  ·
    by_cases cut1_2 : i < 968705
    ·
      exact oddBlockSound 11 966657 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 968705 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 972801
    ·
      exact oddBlockSound 11 970753 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 972801 checked4 i (by omega) (by omega)

end Juggler.Block118
