import Juggler.Descent

namespace Juggler.Block274

private theorem checked1 : oddBlock 11 2244609 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2246657 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2248705 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2250753 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2244609 ≤ i) (hi : i < 2252801) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2248705
  ·
    by_cases cut1_2 : i < 2246657
    ·
      exact oddBlockSound 11 2244609 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2246657 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2250753
    ·
      exact oddBlockSound 11 2248705 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2250753 checked4 i (by omega) (by omega)

end Juggler.Block274
