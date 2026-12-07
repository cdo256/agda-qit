# Repository Workflow

- Do not commit or hand control back with an Agda type-check failure in the file being refactored.
- If work is partial, either keep the unfinished section behind a block comment to the end of the file or use small explicit holes for local incomplete terms.
- Downstream modules may fail while an upstream file is being migrated, but the refactored file and its dependencies must remain type-correct before committing.
