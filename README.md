# Logicstation

One app for reasoning: logic, probability and sets, plus how not to reason. Built for iPad, works on iPhone and desktop. Runs entirely in the browser and works offline once installed.

## What's inside

- **Systems:** Propositional, Categorical, First-order, Higher-order, Modal, Probability, Sets
- **Translate:** English or symbols in; a letter key, symbols, the suggested system and any fallacy flags out
- **Prove:** truth tables, Fitch proofs, first- and higher-order natural deduction, modal tableaux, Venn checks, countermodels, Bayes and argument strength, set laws, ZFC axioms and worked set proofs
- **Diagram:** Venn regions, Kripke models, probability trees, set Venn diagrams
- **Fallacies:** formal, informal, probability, cognitive biases, rhetoric
- **Learn:** glossary entries with Stanford Encyclopedia of Philosophy links
- **Notes:** A4 / A5 / Letter / infinite pages, paper styles, Apple Pencil pens, highlighter, eraser, lasso, text boxes, export and import

## Put it on GitHub Pages

1. Create a new repository (for example `logicstation`) on github.com.
2. Upload every file in this folder to the root of the repository (Add file → Upload files).
3. Go to **Settings → Pages**, set **Source** to *Deploy from a branch*, choose `main` and `/ (root)`, and save.
4. After a minute the app is live at `https://<your-username>.github.io/logicstation/`.

## Install on iPad or iPhone

Open the address in Safari, tap **Share → Add to Home Screen**. It then opens full screen and works offline.

## Updating

After changing any file, open `sw.js` and bump `VERSION` (for example `logicstation-3` → `logicstation-4`) so devices fetch the new files.

## Your data

Arguments, sets and notes are stored on the device only. iOS can clear a web app's storage if it isn't used for a while, so use **Notes → Export notes** now and then and keep the file in Files or iCloud Drive.

## Where the parts came from

- `engine.js`, `helpers.js`: Argument Lab (English reader, analysis, truth tables, Venn, Kripke)
- `fitch-core.js`: PandQ (propositional Fitch prover)
- `lwb-core.js`: Logic Workbench (first- and higher-order natural deduction)
- `modal-tableau.js`: DiamondBox (modal tableaux)
- `sets.js`: Set Workbench, extended with set-builder notation, power sets, ZFC and proofs
- `learn-data.js`: learn content from PandQ, mAEIOw, AllyEx and DiamondBox
- `reason-data.js`, `nd.js`, `notes.js`, `app.js`, `app.css`: new for Logicstation
