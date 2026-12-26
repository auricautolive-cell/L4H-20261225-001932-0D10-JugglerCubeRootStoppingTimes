import Juggler.Descent

namespace Juggler.Block075

private theorem checked1 : oddBlock 11 614401 = true := by decide +kernel
private theorem checked2 : oddBlock 11 616449 = true := by decide +kernel
private theorem checked3 : oddBlock 11 618497 = true := by decide +kernel
private theorem checked4 : oddBlock 11 620545 = true := by decide +kernel

theorem covered (i : Nat) (lo : 614401 ≤ i) (hi : i < 622593) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 618497
  ·
    by_cases cut1_2 : i < 616449
    ·
      exact oddBlockSound 11 614401 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 616449 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 620545
    ·
      exact oddBlockSound 11 618497 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 620545 checked4 i (by omega) (by omega)

end Juggler.Block075
